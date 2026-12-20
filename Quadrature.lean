import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import AntipodalAffinity.Legendre
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import AntipodalAffinity.SphericalPolynomials

noncomputable section
open Set Real Filter
namespace AntipodalAffinity

private lemma signed_abs {u : ℝ → ℝ} {x a : ℝ} (hu : HasDerivAt u a x) (hn : u x ≠ 0) :
    ∃ s : ℝ, |s| = 1 ∧ |u x| = s*u x ∧ HasDerivAt (fun y => |u y|) (s*a) x := by
  rcases hn.lt_or_gt with h | h
  · refine ⟨-1,by simp,by simp [abs_of_neg h],?_⟩
    rw [neg_one_mul]
    exact hu.neg.congr_of_eventuallyEq
      ((hu.continuousAt.eventually_lt continuousAt_const h).mono fun y hy => abs_of_neg hy)
  · refine ⟨1,by simp,by simp [abs_of_pos h],?_⟩
    rw [one_mul]
    exact hu.congr_of_eventuallyEq
      ((continuousAt_const.eventually_lt hu.continuousAt h).mono fun y hy => abs_of_pos hy)

def foldedAngle (u v : ℝ → ℝ) (x : ℝ) :=
  arctan ((|u x| - |v x|)/(|u x|+|v x|))

lemma folded_speed {u v : ℝ → ℝ} {x a b K : ℝ} (hu : HasDerivAt u a x)
    (hv : HasDerivAt v b x) (h : u x ≠ 0) (g : v x ≠ 0)
    (hb : |a*v x - u x*b| ≤ K*(u x^2 + v x^2)) :
    DifferentiableAt ℝ (foldedAngle u v) x ∧ |deriv (foldedAngle u v) x| ≤ K := by
  obtain ⟨s,hs,he,ha⟩ := signed_abs hu h
  obtain ⟨t,ht,hf,hb'⟩ := signed_abs hv g
  have hn := add_pos (abs_pos.mpr h) (abs_pos.mpr g)
  have hd := ((ha.sub hb').div (ha.add hb') hn.ne').arctan
  have hi : 0 < u x^2 + v x^2 := by positivity
  have hh : HasDerivAt (foldedAngle u v)
      ((s*t*(a*v x-u x*b))/(u x^2+v x^2)) x := by
    convert hd using 1
    simp only [Pi.div_apply,Pi.sub_apply,Pi.add_apply]
    have heq : 1 + ((|u x| - |v x|)/(|u x|+|v x|))^2 =
        2*(u x^2+v x^2)/(|u x|+|v x|)^2 := by
      field_simp
      nlinarith [sq_abs (u x),sq_abs (v x)]
    rw [heq]
    field_simp
    rw [he,hf]
    ring
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv, abs_div, abs_mul, abs_mul,hs,ht,one_mul,one_mul,abs_of_pos hi]
  exact (div_le_iff₀ hi).mpr hb

def SpeedBound (u v : ℝ → ℝ) (K x : ℝ) :=
  ∃ a b, HasDerivAt u a x ∧ HasDerivAt v b x ∧ (u x ≠ 0 ∨ v x ≠ 0) ∧
    |a*v x-u x*b| ≤ K*(u x^2+v x^2)

/-- A change between the axes costs at least a quarter turn.
Restricting to consecutive crossings removes all branch choices. -/
lemma quarter_turn {u v : ℝ → ℝ} {a b K : ℝ} (hu : Continuous u) (hv : Continuous v)
    (hk : 0 ≤ K) (hab : a ≤ b) (ha : u a = 0) (hb : v b = 0)
    (hs : ∀ x ∈ Icc a b, SpeedBound u v K x) : π/2 ≤ K*(b-a) := by
  obtain ⟨d,⟨⟨had,hdb⟩,hd⟩,hd'⟩ := (isCompact_Icc.inter_right
    (isClosed_eq hv (continuous_const (y := 0)))).exists_isLeast
    ⟨b,⟨hab,le_rfl⟩,hb⟩
  obtain ⟨c,⟨⟨hac,hcd⟩,hc⟩,hc'⟩ := (isCompact_Icc.inter_right
    (isClosed_eq hu (continuous_const (y := 0)))).exists_isGreatest
    ⟨a,⟨le_rfl,had⟩,ha⟩
  change v d = 0 at hd
  change u c = 0 at hc
  have h (x) (hx : x ∈ Icc c d) := hs x ⟨hac.trans hx.1,hx.2.trans hdb⟩
  have g (x) (hx : x ∈ Icc c d) := (h x hx).choose_spec.choose_spec.2.2.1
  have hvc := (g c ⟨le_rfl,hcd⟩).resolve_left (not_not.mpr hc)
  have hud := (g d ⟨hcd,le_rfl⟩).resolve_right (not_not.mpr hd)
  have hlt : c < d := hcd.lt_of_ne fun he => hud (he ▸ hc)
  have hcont : ContinuousOn (foldedAngle u v) (Icc c d) := by
    apply Real.continuous_arctan.comp_continuousOn
    exact (hu.abs.sub hv.abs).continuousOn.div (hu.abs.add hv.abs).continuousOn
      (fun x hx => by rcases g x hx with h' | h' <;> positivity)
  have hdiff (x) (hx : x ∈ Ioo c d) : DifferentiableAt ℝ (foldedAngle u v) x ∧
      |deriv (foldedAngle u v) x| ≤ K := by
    obtain ⟨r,s,hr,hv',_,hh⟩ := h x (Ioo_subset_Icc_self hx)
    exact folded_speed hr hv'
      (fun e => hx.1.not_ge (hc' (show x ∈ _ from ⟨⟨hac.trans hx.1.le,hx.2.le⟩,e⟩)))
      (fun e => hx.2.not_ge (hd' (show x ∈ _ from ⟨⟨hac.trans hx.1.le,hx.2.le.trans hdb⟩,e⟩))) hh
  obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope _ hlt hcont
    (fun x hx => (hdiff x hx).1.differentiableWithinAt)
  have h1 : foldedAngle u v c = -(π/4) := by
    simp [foldedAngle,hc,neg_div,div_self (abs_ne_zero.mpr hvc),arctan_neg,arctan_one]
  have h2 : foldedAngle u v d = π/4 := by
    simp [foldedAngle,hd,div_self (abs_ne_zero.mpr hud),arctan_one]
  have h3 := (le_abs_self _).trans (hdiff x hx).2
  rw [eq,h1,h2,div_le_iff₀ (sub_pos.mpr hlt)] at h3
  exact le_trans (by linarith : π/2 ≤ K*(d-c)) (mul_le_mul_of_nonneg_left (by linarith) hk)

end AntipodalAffinity
end

noncomputable section
open Real Set
namespace AntipodalAffinity

lemma leg_parity (n : ℕ) (x : ℝ) :
    leg n (-x) = (-1:ℝ)^n * leg n x ∧ slope n (-x) = -((-1:ℝ)^n) * slope n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [leg_succ,slope_succ,flux,ih.1,ih.2,pow_succ]
    constructor <;> ring

lemma no_common (n : ℕ) (x : ℝ) : leg (n+1) x = 0 → leg n x ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h g
    have he := bonnet n x
    rw [h,g] at he
    exact ih g ((mul_eq_zero.mp (show (n+1:ℝ)*leg n x = 0 by linarith)).resolve_left
      (by positivity))

lemma near_one {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) (n : ℕ)
    (h : (n:ℝ)*(n+1)*(1-x) ≤ 1) :
    1 - n*(n+1:ℝ)*(1-x)/2 ≤ leg n x ∧ leg n x ≤ 1 ∧
    0 ≤ slope n x ∧ slope n x ≤ n*(n+1:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at h ⊢
    have h1 : 0 ≤ 1-x := by linarith
    have h2 : (n:ℝ)*(n+1)*(1-x) ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) h1]
    obtain ⟨a,b,c,d⟩ := ih h2
    have hl : 0 ≤ leg n x := by linarith
    have hs : flux n x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith) c
    have hf : -(n:ℝ)*(1-x) ≤ flux n x / (n+1:ℝ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold flux
      nlinarith [mul_nonneg (sq_nonneg (x-1)) c, mul_le_mul_of_nonneg_left d h1]
    rw [leg_succ,slope_succ]
    refine ⟨?_,?_,by positivity,?_⟩
    · nlinarith [mul_nonneg h1 (sub_nonneg.mpr b)]
    · exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs
        (by positivity))).trans (mul_le_one₀ hy hl b)
    · nlinarith [mul_le_of_le_one_left c hy,mul_le_of_le_one_right
        (show 0 ≤ (n:ℝ)+1 by positivity) b]

def radF (n : ℕ) (t : ℝ) := leg (n+1) (cos t) - leg n (cos t)
def radG (n : ℕ) (t : ℝ) := leg (n+1) (cos t) + leg n (cos t)
def radU (n : ℕ) (t : ℝ) := radF n t * (1+cos t)
def radV (n : ℕ) (t : ℝ) := radG n t * sin t

lemma endpoint (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 π) (ht' : t ≤ 1/(n+1:ℝ)) :
    0 < radG n t ∧ (radF n t = 0 → t = 0) := by
  have hk : 0 < (n+1:ℝ) := by positivity
  have hl := (le_div_iff₀ hk).mp ht'
  have hx : 0 ≤ cos t := by
    nlinarith [one_sub_sq_div_two_le_cos (x := t),ht.1,
      mul_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) n)]
  have hy := cos_le_one t
  have hn : (n+1:ℝ)*(n+1+1)*(1-cos t) ≤ 1 := by
    have h : (t*((n:ℝ)+1))^2 ≤ 1 := by
      nlinarith [mul_nonneg ht.1 hk.le]
    nlinarith [mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := t))
        (sq_nonneg ((n:ℝ)+1)),
      mul_nonneg (show 0 ≤ (n:ℝ)*(n+1) by positivity) (sub_nonneg.mpr hy)]
  have hn' : (n:ℝ)*(n+1)*(1-cos t) ≤ 1 := by
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hy)]
  obtain ⟨h0,_,hs,_⟩ := near_one hx hy n hn'
  have hpos : 0 < leg n (cos t) := by linarith
  have h1 := (near_one hx hy (n+1) (by push_cast; exact hn)).1
  push_cast at h1
  constructor
  · unfold radG; linarith
  · intro h
    by_contra he
    have hh := cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2 (lt_of_le_of_ne ht.1 (Ne.symm he))
    rw [cos_zero] at hh
    have hf : flux n (cos t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hs
    rw [radF,leg_succ] at h
    nlinarith [div_nonpos_of_nonpos_of_nonneg hf hk.le,mul_pos (sub_pos.mpr hh) hpos]


lemma radau_system (n : ℕ) (t : ℝ) :
    HasDerivAt (radU n) (-((n:ℝ)+1)*radV n t - sin t * radF n t) t ∧
    HasDerivAt (radV n) (((n:ℝ)+1)*radU n t + cos t * radG n t) t := by
  have h1 := (leg_diff (n+1) (cos t)).1.comp t (hasDerivAt_cos t)
  have h2 := (leg_diff n (cos t)).1.comp t (hasDerivAt_cos t)
  have hs := sin_sq_add_cos_sq t
  constructor
  · convert (h1.sub h2).mul ((hasDerivAt_cos t).const_add 1) using 1
    simp only [radV,radG,radF,Pi.sub_apply,Function.comp_apply,leg_succ,slope_succ,flux]
    field_simp
    ring
  · convert (h1.add h2).mul (hasDerivAt_sin t) using 1
    simp only [radU,radG,radF,Pi.add_apply,Function.comp_apply,leg_succ,slope_succ,flux]
    field_simp
    linear_combination ((n+1:ℝ) * ((cos t + 1) * slope n (cos t) +
      (n+1:ℝ) * leg n (cos t))) * hs

private lemma speed_algebra {F G s c k : ℝ} (h : s^2+c^2 = 1) (hk : 0 < k)
    (hs : 2/π*(1/k) ≤ s) :
    let u := F*(1+c)
    let v := G*s
    |(-k*v-s*F)*v-u*(k*u+c*G)| ≤ ((1+π/4)*k)*(u^2+v^2) := by
  let u := F*(1+c)
  let v := G*s
  have h0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h1 : 2 ≤ π*k*s := by field_simp at hs; linarith
  have h2 : 2*|u*G| * s ≤ u^2+v^2 := by
    have he : |u*G| * s = |u*v| := by
      unfold v
      rw [← mul_assoc,abs_mul (u*G),abs_of_pos h0]
    rw [mul_assoc,he]
    nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v,abs_mul u v]
  have h3 : |u*G| ≤ π/4*k*(u^2+v^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (u*G)),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ π*k by positivity)]
  have he : (-k*v-s*F)*v-u*(k*u+c*G) = -(k*(u^2+v^2)) - u*G := by
    unfold u v
    linear_combination -F*G*h
  change |(-k*v-s*F)*v-u*(k*u+c*G)| ≤ _
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (show 0 ≤ k*(u^2+v^2) by positivity)]
  nlinarith

def safeArc (n : ℕ) := Icc (1/(n+1:ℝ)) (π-1/(n+1:ℝ))

lemma radau_speed (n : ℕ) (t) (ht : t ∈ safeArc n) :
    SpeedBound (radU n) (radV n) ((1+π/4)*(n+1:ℝ)) t := by
  have hk : 0 < 1/(n+1:ℝ) := by positivity
  obtain ⟨ht,hp⟩ := ht
  have h0 := hk.trans_le ht
  have hπ : t < π := by linarith
  have hc : 0 < 1+cos t := by
    have h := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    rw [cos_pi] at h
    linarith
  have hs : 2/π*(1/(n+1:ℝ)) ≤ sin t := by
    rcases le_total t (π/2) with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) (mul_le_sin h0.le h)
    rw [← sin_pi_sub]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : 1/(n+1:ℝ) ≤ π-t) (by positivity))
      (mul_le_sin (by linarith) (by linarith))
  have h := radau_system n t
  refine ⟨_,_,h.1,h.2,?_,speed_algebra (sin_sq_add_cos_sq t) (by positivity) hs⟩
  by_contra! hh
  have hF := (mul_eq_zero.mp hh.1).resolve_right hc.ne'
  have hG := (mul_eq_zero.mp hh.2).resolve_right (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  unfold radF at hF
  unfold radG at hG
  exact no_common n (cos t) (by linarith) (by linarith)


lemma reflect_node {n : ℕ} {t : ℝ} (h : radF n t = 0) : radG n (π-t) = 0 := by
  rw [radG,cos_pi_sub,(leg_parity _ _).1,(leg_parity n _).1,pow_succ]
  rw [radF] at h
  linear_combination -((-1:ℝ)^n) * h

lemma node_bounds {n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 π) (h : radF n t = 0) :
    (t = 0 ∨ 1/(n+1:ℝ) ≤ t) ∧ t ≤ π - 1/(n+1:ℝ) := by
  constructor
  · exact or_iff_not_imp_right.mpr fun g => (endpoint n ht (le_of_not_ge g)).2 h
  · by_contra! hh
    have ht' : π-t ∈ Icc 0 π := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    exact (endpoint n ht' (by linarith)).1.ne' (reflect_node h)

lemma radau_interior (n : ℕ) {a b : ℝ} (ha : a ∈ safeArc n) (hb : b ∈ safeArc n)
    (hf : radF n a = 0) (hg : radG n b = 0) :
    π/2 ≤ ((1+π/4)*(n+1:ℝ))*|a-b| := by
  have hu : Continuous (radU n) := by unfold radU radF; fun_prop
  have hv : Continuous (radV n) := by unfold radV radG; fun_prop
  have hx : radU n a = 0 := by simp [radU,hf]
  have hy : radV n b = 0 := by simp [radV,hg]
  rcases le_total a b with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact quarter_turn hu hv (by positivity) h hx hy fun t ht =>
      radau_speed n t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply quarter_turn hv hu (by positivity) h hy hx
    intro t ht
    obtain ⟨x,y,hx,hy,hne,he⟩ := radau_speed n t ⟨hb.1.trans ht.1,ht.2.trans ha.2⟩
    refine ⟨y,x,hy,hx,hne.symm,?_⟩
    rw [abs_sub_comm, mul_comm (radV _ _),mul_comm y,add_comm (_^2)]
    exact he

/-- Lemma 9.4 in the defining zero set of the right Radau rule.
Here n+1 is the number of nodes, including 1. -/
theorem radauGap (n : ℕ) (a b : ℝ) (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (hf : leg (n+1) (cos a) = leg n (cos a)) (hg : leg (n+1) (cos b) = leg n (cos b)) :
    (2*π/(4+π))/(n+1:ℝ) ≤ |a+b-π| := by
  have hf' : radF n a = 0 := sub_eq_zero.mpr hf
  have hg' : radF n b = 0 := sub_eq_zero.mpr hg
  obtain ⟨ha',hua⟩ := node_bounds ha hf'
  obtain ⟨hb',hub⟩ := node_bounds hb hg'
  have h : 2*π/(4+π) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [pi_le_four])
  have ht := div_le_div_of_nonneg_right h (show 0 ≤ (n+1:ℝ) by positivity)
  rcases ha' with rfl | ha'
  · exact ht.trans (le_trans (by linarith) (neg_le_abs _))
  rcases hb' with rfl | hb'
  · exact ht.trans (le_trans (by linarith) (neg_le_abs _))
  have he := radau_interior n (a := a) (b := π-b) ⟨ha',hua⟩
    ⟨by linarith,by linarith⟩ hf' (reflect_node hg')
  rw [show a-(π-b) = a+b-π by ring] at he
  field_simp
  nlinarith

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

lemma leg_power_orth (m n : ℕ) (hm : m < n) :
    (∫ z in (-1:ℝ)..1, leg n z * z^m) = 0 := by
  induction m generalizing n with
  | zero => simpa using leg_orth hm
  | succ m ih =>
    obtain _ | j := n
    · omega
    have he (z) : leg (j+1) z * z^(m+1) =
        ((j+2:ℝ)*(leg (j+2) z * z^m)+(j+1:ℝ)*(leg j z * z^m))/(2*j+3:ℝ) := by
      apply (eq_div_iff (by positivity)).mpr
      linear_combination -(z^m)*bonnet j z
    simp_rw [he]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable
      (by fun_prop) _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,ih _ (by omega),ih _ (by omega)]
    simp

lemma leg_uni_orth {m n : ℕ} (hm : m < n) {f : ℝ → ℝ} (h : f ∈ uni m) :
    (∫ z in (-1:ℝ)..1, leg n z * f z) = 0 := by
  induction h using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact leg_power_orth _ _ (hi.trans_lt hm)
  | zero => simp
  | add p q hp hq a b =>
    simp only [Pi.add_apply,mul_add]
    rw [intervalIntegral.integral_add (((continuous_leg _).mul (uni_cont hp)).intervalIntegrable _ _)
      (((continuous_leg _).mul (uni_cont hq)).intervalIntegrable _ _),a,b,add_zero]
  | smul r p _ a =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (leg n _) r,
      intervalIntegral.integral_const_mul,a,mul_zero]

lemma lagrange_degree {k : ℕ} (z : Fin k → ℝ) (s : Finset (Fin k)) :
    (fun t : ℝ => ∏ j ∈ s, (t-z j)) ∈ uni s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using uni_const 0 1
  | @insert j s h ih =>
    rw [Finset.card_insert_of_notMem h]
    simpa only [Pi.mul_def,Pi.sub_apply,Finset.prod_insert h,mul_comm] using
      uni_mul ih ((uni 1).sub_mem uni_id (uni_const 1 (z j)))

/-- The hypotheses of a positive right-endpoint Legendre–Gauss–Radau rule. -/
structure RightRadau (k : ℕ) where
  node : Fin k → ℝ
  weight : Fin k → ℝ
  distinct : Function.Injective node
  bounds : ∀ j, node j ∈ Icc (-1:ℝ) 1
  endpoint : ∃ j, node j = 1
  positive : ∀ j, 0 < weight j
  exactness : ∀ f ∈ uni (2*k-2), ∑ j, weight j * f (node j) = ∫ z in (-1:ℝ)..1, f z

lemma RightRadau.root {n : ℕ} (R : RightRadau (n+2)) (i : Fin (n+2)) :
    leg (n+2) (R.node i) = leg (n+1) (R.node i) := by
  classical
  obtain ⟨j,hj⟩ := R.endpoint
  by_cases hij : i = j
  · simp [hij,hj]
  let s := (Finset.univ.erase i).erase j
  let p (z : ℝ) := ∏ a ∈ s, (z-R.node a)
  have hs : s.card = n := by
    unfold s
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hij]),Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ,Fintype.card_fin]; omega
  have hp : p ∈ uni n := hs ▸ lagrange_degree R.node s
  have hp' : p (R.node i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      (R.distinct h.symm))
  let f := (leg (n+2) - leg (n+1)) * p
  have hf : f ∈ uni (2*(n+2)-2) := uni_mono (by omega : n+2+n ≤ 2*(n+2)-2)
    (uni_mul ((uni _).sub_mem (uni_leg _) (uni_mono (by omega : n+1 ≤ n+2) (uni_leg _))) hp)
  have he := R.exactness f hf
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at he
  · simp only [f,Pi.mul_apply,Pi.sub_apply,sub_mul] at he
    rw [intervalIntegral.integral_sub (((continuous_leg _).mul (uni_cont hp)).intervalIntegrable _ _)
      (((continuous_leg _).mul (uni_cont hp)).intervalIntegrable _ _),
      leg_uni_orth (by omega : n < n+2) hp,leg_uni_orth (by omega : n < n+1) hp,
      sub_zero] at he
    apply sub_eq_zero.mp
    rw [mul_eq_zero] at he
    have hh := he.resolve_left (R.positive i).ne'
    rw [← sub_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right hp'
  intro a _ hai
  by_cases h : a = j
  · simp [f,h,hj]
  have h0 : p (R.node a) = 0 := Finset.prod_eq_zero (i := a)
    (by simp [s,h,hai]) (by simp)
  simp [f,h0]

/-- Lemma 9.4. Pairwise separation for all indices of every such rule. -/
theorem radau_separation (k : ℕ) (hk : 2 ≤ k) (R : RightRadau k) (i j : Fin k) :
    (2*π/(4+π))/k ≤ |arccos (R.node i)+arccos (R.node j)-π| := by
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at he
  subst k
  have h (i) : leg (n+2) (cos (arccos (R.node i))) =
      leg (n+1) (cos (arccos (R.node i))) := by
    rw [cos_arccos (R.bounds _).1 (R.bounds _).2]; exact R.root i
  simpa [add_assoc,one_add_one_eq_two] using radauGap (n+1) _ _ ⟨arccos_nonneg _, arccos_le_pi _⟩
    ⟨arccos_nonneg _, arccos_le_pi _⟩ (h i) (h j)

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

lemma leg_norm (n : ℕ) :
    (2*n+1:ℝ)*(∫ z in (-1:ℝ)..1, leg n z * leg n z) = 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := 1) (fun z _ => ((leg_diff n z).1.mul (leg_diff (n+1) z).1))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  simp only [Pi.mul_apply,leg_one,leg_neg_one,pow_succ (-1:ℝ) n] at h
  have hh : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; simp
  have hs : (∫ z in (-1:ℝ)..1, slope n z * leg (n+1) z) = 0 := by
    simpa only [mul_comm] using slope_orth (Nat.lt_succ_self n)
  rw [hs] at h
  have he : (∫ z in (-1:ℝ)..1, leg n z * slope (n+1) z) = 2 := by linarith
  cases n with
  | zero => norm_num
  | succ m =>
    have heq (z) : leg (m+1) z * slope (m+2) z =
        leg (m+1) z * slope m z + (2*m+3:ℝ) * (leg (m+1) z * leg (m+1) z) := by
      rw [slope_step]; ring
    simp_rw [heq] at he
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),slope_orth (Nat.lt_succ_self m),
      intervalIntegral.integral_const_mul] at he
    push_cast; linarith

/-- Reproducing kernel at the endpoint for degrees through m. -/
def kernelSum (m : ℕ) (z : ℝ) := ∑ j ∈ Finset.range (m+1), (2*j+1:ℝ)*leg j z

lemma kernel_poly (m : ℕ) : kernelSum m ∈ uni m := by
  rw [show kernelSum m = ∑ j ∈ Finset.range (m+1), (2*j+1:ℝ) • leg j from
    funext fun z => by simp [kernelSum,Finset.sum_apply]]
  exact Submodule.sum_mem _ fun j hj => (uni m).smul_mem _
    (uni_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (uni_leg j))

@[fun_prop] lemma kernel_cont (m) : Continuous (kernelSum m) := uni_cont (kernel_poly m)

lemma weight_sum (m : ℕ) : (∑ j ∈ Finset.range (m+1), (2*j+1:ℝ)) = (m+1:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

lemma kernel_int (m : ℕ) :
    (∫ z in (-1:ℝ)..1, kernelSum m z * kernelSum m z) = 2*(m+1:ℝ)^2 := by
  have he (j) (hj : j ∈ Finset.range (m+1)) :
      (∫ z in (-1:ℝ)..1, kernelSum m z * leg j z) = 2 := by
    simp only [kernelSum,Finset.sum_mul,mul_assoc]
    rw [intervalIntegral.integral_finset_sum (fun i _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _),Finset.sum_eq_single_of_mem j hj]
    · rw [intervalIntegral.integral_const_mul,leg_norm]
    intro i _ hi
    rw [intervalIntegral.integral_const_mul]
    rcases hi.lt_or_gt with h | h
    · simp only [mul_comm (leg i _),leg_orth h,mul_zero]
    · rw [leg_orth h,mul_zero]
  have h (z) : kernelSum m z * kernelSum m z =
      ∑ j ∈ Finset.range (m+1), (2*j+1:ℝ)*(kernelSum m z * leg j z) := by
    simp only [mul_left_comm (2*(_ : ℝ)+1) (kernelSum m z), ← Finset.mul_sum]
    rfl
  simp_rw [h]
  rw [intervalIntegral.integral_finset_sum (fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _),← weight_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul,he i hi,mul_comm]


def angular (x y : Sphere 3) := Real.arccos (proj x.val y)

lemma kernel_lower (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (hm : m*t ≤ 1) :
    (m+1:ℝ)^2/2 ≤ kernelSum m (Real.cos t) := by
  rw [← weight_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have he : (i:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : 1/2 ≤ leg i (Real.cos t) := by
    by_cases h0 : i = 0
    · simp [h0]; norm_num
    have h1 : (1:ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
    have hi' := (mul_le_mul_of_nonneg_right he ht).trans hm
    have ht' : t ≤ 1 := by nlinarith
    have hc := Real.one_sub_sq_div_two_le_cos (x := t)
    have hnn : 0 ≤ Real.cos t := by nlinarith
    have hcos := Real.cos_le_one t
    have hs : ((i:ℝ)*t)^2 ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ht]
    have hb : (i:ℝ)*(i+1)*(1-Real.cos t) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (i:ℝ)),
        mul_nonneg (show 0 ≤ (i:ℝ)*(i-1) by nlinarith) (sub_nonneg.mpr hcos)]
    linarith [(near_one hnn hcos i hb).1]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (2*i+1:ℝ) by positivity)]

lemma cap_bound (Q : Measure (Sphere 3)) [IsProbabilityMeasure Q] (m N : ℕ) (hm : m+m ≤ N)
    (hQ : Matches N Q) (x : Sphere 3) (r : ℝ) (hr : m*r ≤ 1) :
    Q.real {y | angular x y < r} ≤ 4/(m+1:ℝ)^2 := by
  let f y := kernelSum m (proj x.val y) * kernelSum m (proj x.val y)
  have hp := uni_mono hm (uni_mul (kernel_poly m) (kernel_poly m))
  have hf : f ∈ polys N := uni_proj x hp
  have he : (∫ y, f y ∂Q) = (m+1:ℝ)^2 := by
    rw [hQ f hf]
    exact (zonal_poly x hp).trans (by simp only [Pi.mul_apply,kernel_int]; ring)
  let c := ((m+1:ℝ)^2/2)^2
  have hs : {y | angular x y < r} ⊆ {y | c ≤ f y} := by
    intro y hy
    have h1 : |proj x.val y| ≤ 1 := by
      simpa [proj] using abs_real_inner_le_norm x.val y.val
    have hh := kernel_lower m (Real.arccos_nonneg (proj x.val y))
      ((mul_le_mul_of_nonneg_left (show angular x y ≤ r from le_of_lt hy)
        (Nat.cast_nonneg (α := ℝ) m)).trans hr)
    rw [Real.cos_arccos (abs_le.mp h1).1 (abs_le.mp h1).2] at hh
    change c ≤ f y
    unfold c f
    rw [← sq]
    exact pow_le_pow_left₀ (by positivity) hh 2
  have hh := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := Q) hs)
    (show 0 ≤ c by unfold c; positivity)).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => mul_self_nonneg _)
        (intCont Q (poly_cont hf)) c)
  rw [he] at hh
  refine (le_div_iff₀ (by positivity)).mpr ?_
  apply le_of_mul_le_mul_left _ (show 0 < (m+1:ℝ)^2 by positivity)
  unfold c at hh
  linear_combination 4*hh

/-- Lemma 9.5. Local mass of an arbitrary positive exact cubature.
The constant is uniform in the center, rule and degree. -/
theorem capMass (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ Q : Measure (Sphere 3), IsProbabilityMeasure Q →
      Matches (2*k-2) Q → ∀ x : Sphere 3,
        Q.real {y | angular x y < b/k} ≤ C/k^2 := by
  refine ⟨4*(1+b)^2,by positivity,?_⟩
  intro k hk Q hQ hm x
  let m := ⌊(k:ℝ)/(1+b)⌋₊
  have hp : 0 < (k:ℝ) := by positivity
  have hl : (m:ℝ)*(1+b) ≤ k := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have hu : (k:ℝ) < (m+1:ℝ)*(1+b) := (div_lt_iff₀ (by positivity)).mp
    (Nat.lt_floor_add_one _)
  have hmk : m < k := by
    have ht : (m:ℝ) < k := by nlinarith [mul_pos hp hb]
    exact_mod_cast ht
  have hr : m*(b/k) ≤ (1:ℝ) := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hp).mpr (by linarith)
  apply le_trans (cap_bound Q m _ (by omega : m+m ≤ 2*k-2) hm x _ hr)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ hp.le hu.le 2]

end AntipodalAffinity
end
