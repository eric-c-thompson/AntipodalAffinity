import AntipodalAffinity.Invisibility
import Mathlib.Tactic.LinearCombination
import AntipodalAffinity.Harmonics
import AntipodalAffinity.Quadrature

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

def C₀ : ℝ := (1 + Real.sqrt 2)/2
def pairLoss (e o : ℝ) := e - Real.sqrt (e^2 - o^2)

/-- Theorem 7.1, pointwise estimate (23). -/
theorem pointwise {e o : ℝ} (h : |o| ≤ e) :
    pairLoss e o ≤ C₀ * ((e-1)^2 + o^2) := by
  have he := (abs_nonneg o).trans h
  rcases he.eq_or_lt with h0 | he
  · subst e
    have hh := abs_nonpos_iff.mp h
    subst o
    simp [pairLoss,C₀]
    positivity
  have hc : 0 < C₀ := by unfold C₀; positivity
  have hsq := Real.sq_sqrt (show 0 ≤ e^2 - o^2 by
    nlinarith [sq_abs o,abs_nonneg o])
  let g := Real.sqrt (e^2 - o^2)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hl : 0 ≤ e - g := by change g^2 = _ at hsq; nlinarith [sq_nonneg o]
  have hc' : 0 ≤ C₀ * ((e-1)^2+e^2) - e := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have ht := mul_nonneg (show 0 ≤ 1 + Real.sqrt 2 by positivity)
      (sq_nonneg (e-Real.sqrt 2/2))
    unfold C₀
    linear_combination ht - (e - 1/4 - Real.sqrt 2 / 4) * hs
  have heq : o^2 = (e-g)*(e+g) := by unfold g; linarith
  change e-g ≤ _
  apply le_of_mul_le_mul_left _ he
  calc
    e * (e-g) ≤ e * (C₀ * ((e-1)^2 + o^2)) := by
      rw [heq]
      linear_combination (e-g) * hc' + C₀*g * sq_nonneg (e-1) +
        C₀*e*g * hl

/-- Optimality concerns the pointwise inequality alone. -/
theorem pointwise_sharp (c : ℝ) (h : ∀ e o : ℝ, |o| ≤ e →
    pairLoss e o ≤ c * ((e-1)^2+o^2)) : C₀ ≤ c := by
  let u := Real.sqrt 2/2
  have hu : 0 < u := by unfold u; positivity
  have ht := h u u (abs_of_pos hu).le
  simp only [pairLoss,sub_self,Real.sqrt_zero,sub_zero] at ht
  apply le_of_mul_le_mul_right _ (show 0 < (u-1)^2+u^2 by positivity)
  refine le_trans (le_of_eq ?_) ht
  unfold C₀ u
  linear_combination (Real.sqrt 2 - 1)/4 * Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)


def oddPart (p : Sphere 3 → ℝ) (x : Sphere 3) := (p x - p (antipode x))/2

lemma reversal_integral (f : Sphere 3 → ℝ) :
    (∫ x, f (antipode x) ∂uniform) = ∫ x, f x ∂uniform :=
  (show MeasurePreserving antipode uniform uniform from
    ⟨continuous_antipode.measurable,uniform_reverse⟩).integral_comp
      antiEquiv.measurableEmbedding f

private lemma square_int {p : Sphere 3 → ℝ} (h : MemLp p 2 uniform) :
    Integrable (fun x => p x ^ 2) uniform := by
  simpa only [Pi.mul_apply,sq,Pi.mul_def] using h.integrable_mul h

private lemma abs_mean_le {p : Sphere 3 → ℝ} (h : MemLp p 2 uniform) :
    (∫ x, |p x| ∂uniform) ≤ Real.sqrt (∫ x, p x^2 ∂uniform) := by
  let m := ∫ x, |p x| ∂uniform
  have hi : Integrable (fun x => |p x|) uniform := (h.integrable (by norm_num)).abs
  have hv : 0 ≤ ∫ x, (p x^2 - 2*m*|p x|) + m^2 ∂uniform :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_abs (p x),sq_nonneg (|p x|-m)]
  have hh : Integrable (fun x => p x^2-2*m*|p x|) uniform :=
    (square_int h).sub (hi.const_mul _)
  rw [integral_add hh (integrable_const _),
    integral_sub (square_int h) (hi.const_mul _), integral_const_mul, integral_const] at hv
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hv
  apply (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).mpr
  unfold m at hv
  nlinarith

/-- Theorem 7.1 before the spectral estimates. The floor need only hold a.e. -/
theorem recoveryL2 {p : Sphere 3 → ℝ} (hm : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (hi : (∫ x, p x ∂uniform) = 1) (h : MemLp p 2 uniform) :
    1 - chi (areaLaw p) ≤ min 1 (min (Real.sqrt (∫ x, oddPart p x^2 ∂uniform))
      (C₀ * ∫ x, (p x-1)^2 ∂uniform)) ∧
    ∀ k : ℝ, 0 < k → (∀ᵐ x ∂uniform, k ≤ p x) →
      1 - chi (areaLaw p) ≤ (∫ x, oddPart p x^2 ∂uniform)/(2*k) := by
  haveI := areaLaw_prob hn hi
  let q x := p (antipode x)
  let e x := (p x + q x)/2
  let g x := Real.sqrt (p x * q x)
  have hq : MemLp q 2 uniform := h.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  have ho : MemLp (oddPart p) 2 uniform := by
    simpa only [oddPart,div_eq_mul_inv,Pi.sub_def,mul_comm] using (h.sub hq).const_mul (2:ℝ)⁻¹
  have he : Integrable e uniform :=
    ((h.integrable (by norm_num)).add (hq.integrable (by norm_num))).div_const _
  have hg (x) : g x ^ 2 = p x * q x := Real.sq_sqrt (mul_nonneg (hn x) (hn _))
  have hg' (x) : 0 ≤ g x := Real.sqrt_nonneg _
  have he' (x) : 0 ≤ e x := div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)
  have heq (x) : e x^2 - oddPart p x^2 = p x * q x := by unfold e oddPart q; ring
  have hle (x) : |oddPart p x| ≤ e x := by
    unfold e oddPart q
    exact abs_le.mpr ⟨by linarith [hn x],by linarith [hn (antipode x)]⟩
  have hgi : Integrable g uniform := by
    apply he.mono' (hm.mul (hm.comp continuous_antipode.measurable)).sqrt.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖g x‖ ≤ e x
      rw [Real.norm_eq_abs,abs_of_nonneg (hg' x)]
      nlinarith [heq x,hg x,sq_nonneg (oddPart p x),he' x]
  have hl : 1 - chi (areaLaw p) = ∫ x, e x - g x ∂uniform := by
    rw [integral_sub he hgi,chi_areaLaw hm hn hi]
    congr 1
    unfold e q
    rw [integral_div,integral_add (h.integrable (by norm_num)) (hq.integrable (by norm_num)),
      reversal_integral,hi]; norm_num
  refine ⟨le_min (by linarith [chi_nonneg (areaLaw p)]) (le_min ?_ ?_),?_⟩
  · rw [hl]
    apply le_trans _ (abs_mean_le ho)
    apply integral_mono (he.sub hgi) (ho.integrable (by norm_num)).abs
    intro x
    change e x - g x ≤ |oddPart p x|
    nlinarith [heq x,hg x,hg' x,sq_abs (oddPart p x),hle x,
      mul_le_mul_of_nonneg_right (hle x) (abs_nonneg (oddPart p x))]
  · rw [hl]
    have hu := square_int (h.sub (memLp_const 1))
    have hv := square_int (hq.sub (memLp_const 1))
    let u x := (p x - 1)^2
    let v x := (q x - 1)^2
    have hu' : Integrable u uniform := hu
    have hv' : Integrable v uniform := hv
    calc
      _ ≤ ∫ x, C₀ * ((u x + v x)/2) ∂uniform := by
        apply integral_mono (he.sub hgi) (((hu'.add hv').div_const 2).const_mul _)
        intro x
        have hx := pointwise (hle x)
        rw [pairLoss,heq] at hx
        have he'' : (e x-1)^2 + oddPart p x^2 = (u x + v x)/2 := by
          unfold e oddPart u v q; ring
        rw [he''] at hx
        exact hx
      _ = _ := by
        rw [integral_const_mul,integral_div,integral_add hu' hv',
          show (∫ x, v x ∂uniform) = ∫ x, u x ∂uniform from reversal_integral u]
        unfold u; ring
  · intro k hk hk'
    rw [hl,← integral_div]
    have hr : ∀ᵐ x ∂uniform, k ≤ q x := by
      refine ae_of_ae_map (p := fun y => k ≤ p y) continuous_antipode.measurable.aemeasurable ?_
      rw [← reversal,uniform_reverse]; exact hk'
    apply integral_mono_ae (he.sub hgi) ((square_int ho).div_const _)
    filter_upwards [hk',hr] with x hx hy
    change e x - g x ≤ _ / _
    apply (le_div_iff₀ (by positivity : 0 < 2*k)).mpr
    have hb : k ≤ g x := by nlinarith [hg x,hg' x,mul_le_mul hx hy hk.le (hn x)]
    have ha : k ≤ e x := by unfold e; linarith
    have hc : g x ≤ e x := by nlinarith [heq x,hg x,sq_nonneg (oddPart p x),he' x]
    nlinarith [heq x,hg x,mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ e x + g x - 2*k by linarith)]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

/- For each mode, scale its gradient by K/λ above the cutoff and by
zero below. The third component records the unused squared norm. -/
private abbrev Triple := ScalarL2 × VectorL2 × ScalarL2

open scoped Classical
variable (s : ℕ → ℝ)

private def liftMode (K : ℝ) (n : ℕ) (a : X) : Triple :=
  (Y n a, s n • DY n a, Real.sqrt (K - s n ^ 2 * eig n) • Y n a)

private def lifts (K : ℝ) := Submodule.span ℝ {u : Triple | ∃ n a, u = liftMode s K n a}

private lemma lift_norm {K : ℝ} (hs : ∀ i, s i ^ 2 * eig i ≤ K) (n m : ℕ) (a b : X) :
    let u := liftMode s K n a
    let v := liftMode s K m b
    ⟪u.2.1,v.2.1⟫ + ⟪u.2.2,v.2.2⟫ = K * ⟪u.1,v.1⟫ := by
  simp only [liftMode,real_inner_smul_left,real_inner_smul_right,mode_pair]
  by_cases h : n = m
  · subst m
    have he := sub_nonneg.mpr (hs n)
    linear_combination ⟪Y n a,Y n b⟫ * Real.sq_sqrt he
  · simp [mode_disjoint h]

private lemma lift_iso {K : ℝ} (hs : ∀ i, s i ^ 2 * eig i ≤ K) {u v : Triple} (hu : u ∈ lifts s K)
    (hv : v ∈ lifts s K) :
    ⟪u.2.1,v.2.1⟫ + ⟪u.2.2,v.2.2⟫ = K * ⟪u.1,v.1⟫ := by
  induction hu,hv using Submodule.span_induction₂ with
  | mem_mem u v hx hy =>
    obtain ⟨n,a,rfl⟩ := hx
    obtain ⟨m,b,rfl⟩ := hy
    exact lift_norm s hs n m a b
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k =>
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left]
    linarith
  | add_right _ _ _ _ _ _ h k =>
    simp only [Prod.fst_add,Prod.snd_add,inner_add_right]
    linarith
  | smul_left r _ _ _ _ h =>
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left]
    linear_combination r*h
  | smul_right r _ _ _ _ h =>
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right]
    linear_combination r*h

/-- Spectral estimate by duality on the finite span, then L² density. -/
lemma weighted_gap {K : ℝ} (hs : ∀ i, s i ^ 2 * eig i ≤ K) (u : ScalarL2) (g : VectorL2)
    (hw : ∀ n a, s n * ⟪g,DY n a⟫ = K*⟪u,Y n a⟫) :
    K * ‖u‖^2 ≤ ‖g‖^2 := by
  have h (f : ScalarL2) (hf : f ∈ harmonicSpan) :
      ∃ q : Triple, q ∈ lifts s K ∧ q.1 = f ∧ ⟪g,q.2.1⟫ = K*⟪u,f⟫ := by
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨n,a,rfl⟩ := h
      refine ⟨liftMode s K n a,Submodule.subset_span ⟨n,a,rfl⟩,rfl,?_⟩
      simp only [liftMode,real_inner_smul_right,hw]
    | zero => exact ⟨0,Submodule.zero_mem _,rfl,by simp⟩
    | add x y _ _ h k =>
      obtain ⟨q,hq,rfl,hq'⟩ := h
      obtain ⟨r,hr,rfl,hr'⟩ := k
      exact ⟨q+r,Submodule.add_mem _ hq hr,rfl,by simp [inner_add_right,hq',hr',mul_add]⟩
    | smul r x _ h =>
      obtain ⟨q,hq,rfl,hq'⟩ := h
      exact ⟨r • q,Submodule.smul_mem _ r hq,rfl,by simp [real_inner_smul_right,hq'];ring⟩
  have he : ∀ f ∈ harmonicSpan, 2*K*⟪u,f⟫ ≤ ‖g‖^2 + K*‖f‖^2 := by
    intro f hf
    obtain ⟨q,hq,rfl,hq'⟩ := h f hf
    have hi := lift_iso s hs hq hq
    simp only [real_inner_self_eq_norm_sq] at hi
    have hn := sq_nonneg ‖g-q.2.1‖
    rw [norm_sub_sq_real] at hn
    linarith [sq_nonneg ‖q.2.2‖]
  have hh : 2*K*⟪u,u⟫ ≤ ‖g‖^2 + K*‖u‖^2 :=
    closure_minimal (s := (harmonicSpan : Set ScalarL2))
      (t := {f | 2*K*⟪u,f⟫ ≤ ‖g‖^2 + K*‖f‖^2}) (fun _ hf => he _ hf)
      (isClosed_le (by fun_prop) (by fun_prop)) (modes_dense u)
  rw [real_inner_self_eq_norm_sq] at hh
  linarith


lemma spectral_bound (s : Set ℕ) {K : ℝ} (hk : 0 < K) (hs : ∀ i ∈ s, K ≤ eig i) (u : ScalarL2) (g : VectorL2)
    (low : ∀ n a, n ∉ s → ⟪u,Y n a⟫ = 0)
    (high : ∀ n a, n ∈ s → ⟪g,DY n a⟫ = eig n * ⟪u,Y n a⟫) :
    K * ‖u‖^2 ≤ ‖g‖^2 := by
  apply weighted_gap (fun n => if n ∈ s then K / eig n else 0) _ u g
  · intro n a
    split
    next h =>
      rw [high n a h]
      have := hk.trans_le (hs n h)
      field_simp
    next h => simp [low n a h]
  · intro n
    dsimp only
    split
    next h =>
      have hn := hs _ h
      have hp := hk.trans_le hn
      field_simp
      nlinarith
    next => simpa using hk.le

def nextOdd (N : ℕ) := N+1+N%2
lemma nextOdd_spec (N : ℕ) : N < nextOdd N ∧ Odd (nextOdd N) ∧
    ∀ j, N < j → Odd j → nextOdd N ≤ j := by
  unfold nextOdd
  simp only [Nat.odd_iff]
  refine ⟨by omega,by omega,?_⟩
  intro j hj ho; omega

lemma eig_mono {n m : ℕ} (h : n ≤ m) : eig n ≤ eig m := by
  have h' : (n:ℝ) ≤ m := by exact_mod_cast h
  unfold eig; gcongr

lemma eig_pos {n : ℕ} (h : 0 < n) : 0 < eig n := by unfold eig; positivity

lemma mode_reverse (n : ℕ) (a x : X) :
    mode n a (antipode x) = (-1:ℝ)^n * mode n a x := by
  rw [mode,proj_neg,(leg_parity _ _).1]; rfl

lemma mode_mean {n : ℕ} (hn : 0 < n) (a : X) :
    (∫ x, mode n a x ∂uniform) = 0 := by
  unfold mode
  rw [zonal_poly a (uni_leg n)]
  simp [show (∫ z in (-1:ℝ)..1, leg n z) = 0 by simpa using leg_orth hn]

lemma odd_lp {p : X → ℝ} (h : MemLp p 2 uniform) : MemLp (oddPart p) 2 uniform := by
  have hq := h.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  simpa only [oddPart,div_eq_mul_inv,Pi.sub_def,mul_comm,Function.comp_def]
    using (h.sub hq).const_mul (2:ℝ)⁻¹

lemma odd_inner {p : X → ℝ} (h : MemLp p 2 uniform) (n : ℕ) (a : X) :
    ⟪(odd_lp h).toLp _,Y n a⟫ = (1-(-1:ℝ)^n)/2 * ⟪h.toLp _,Y n a⟫ := by
  have hq := h.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  have he : (∫ x, p (antipode x) * mode n a x ∂uniform) =
      (-1:ℝ)^n * ∫ x, p x * mode n a x ∂uniform := by
    rw [← reversal_integral (fun x => p (antipode x) * mode n a x)]
    simp only [antipode_twice,mode_reverse,mul_left_comm (p _) ((-1:ℝ)^n),
      integral_const_mul]
  have hi : Integrable (fun x => p x * mode n a x) uniform :=
    h.integrable_mul (lpCont (mode_cont _ _))
  have hj : Integrable (fun x => p (antipode x) * mode n a x) uniform :=
    hq.integrable_mul (lpCont (mode_cont _ _))
  unfold Y
  rw [pair_real,pair_real]
  simp only [oddPart,div_mul_eq_mul_div,sub_mul]
  rw [integral_div,integral_sub hi hj,he]
  ring

lemma square_norm {p : X → ℝ} (hp : MemLp p 2 uniform) :
    ‖hp.toLp _‖^2 = ∫ x, p x^2 ∂uniform := by
  rw [← real_inner_self_eq_norm_sq,pair_real]; simp only [sq]

lemma energy_norm {g : X → V} (hg : MemLp g 2 uniform) :
    ‖hg.toLp _‖^2 = energy g := by
  rw [← real_inner_self_eq_norm_sq,pair_L2]
  simp only [energy,real_inner_self_eq_norm_sq]

lemma spectral_gaps (N : ℕ) {p : X → ℝ} {g : X → V} (h : Sobolev p g)
    (hm : Measurable p) (hn : ∀ x, 0 ≤ p x) (ht : Matches N (areaLaw p)) :
    (∫ x, (p x-1)^2 ∂uniform) ≤ energy g / eig (N+1) ∧
      (∫ x, oddPart p x^2 ∂uniform) ≤ energy g / eig (nextOdd N) := by
  let hp := h.lp
  let hu := hp.sub (memLp_const 1)
  have he (i : ℕ) (a : X) : ⟪hu.toLp _,Y i a⟫ =
      ⟪hp.toLp _,Y i a⟫ - ∫ x, mode i a x ∂uniform := by
    unfold Y
    rw [MemLp.toLp_sub hp (memLp_const 1),inner_sub_left,pair_real,pair_real]
    simp
  have hh (i : ℕ) (a : X) (hi : i ≤ N) :
      ⟪hp.toLp _,Y i a⟫ = ∫ x, mode i a x ∂uniform := by
    have hx := ht _ (uni_proj a (uni_mono hi (uni_leg i)))
    rw [areaLaw_int hm hn] at hx
    unfold Y
    rw [pair_real]
    exact hx
  constructor
  · have ha := eig_pos (Nat.succ_pos N)
    have hx := spectral_bound {i | N < i} ha (fun _ hi => eig_mono hi)
      (hu.toLp _) (h.lg.toLp _) (by
        intro i a hi
        rw [he,hh i a (le_of_not_gt hi),sub_self]) (by
        intro i a hi
        rw [he,mode_mean (lt_of_le_of_lt (Nat.zero_le N) hi),sub_zero]
        exact h.mode_pair i a)
    rw [square_norm,energy_norm,mul_comm] at hx
    exact (le_div_iff₀ ha).mpr hx
  · have ha := eig_pos (lt_of_le_of_lt (Nat.zero_le N) (nextOdd_spec N).1)
    have hx := spectral_bound {i | N < i ∧ Odd i} ha
      (fun i hi => eig_mono ((nextOdd_spec N).2.2 i hi.1 hi.2))
      ((odd_lp hp).toLp _) (h.lg.toLp _) (by
        intro i a hi
        rw [odd_inner hp]
        by_cases hodd : Odd i
        · have hi' : i ≤ N := le_of_not_gt fun h' => hi ⟨h',hodd⟩
          have him : 0 < i := by rw [Nat.odd_iff] at hodd; omega
          rw [hh i a hi',mode_mean him,mul_zero]
        · simp [(Nat.not_odd_iff_even.mp hodd).neg_one_pow]) (by
        intro i a hi
        rw [odd_inner hp,hi.2.neg_one_pow]
        norm_num
        exact h.mode_pair i a)
    rw [square_norm,energy_norm,mul_comm] at hx
    exact (le_div_iff₀ ha).mpr hx


lemma density_rep {p : X → ℝ} {g : X → V} (h : Sobolev p g)
    (hn : ∀ᵐ x ∂uniform, 0 ≤ p x) :
    ∃ q, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ p =ᵐ[uniform] q ∧ Sobolev q g ∧
      areaLaw p = areaLaw q := by
  let f := h.lp.aestronglyMeasurable
  let q := fun x => max 0 (f.mk p x)
  have he : p =ᵐ[uniform] q := by
    filter_upwards [f.ae_eq_mk,hn] with x hx hy
    exact (max_eq_right hy).symm.trans (congrArg (max 0) hx)
  refine ⟨q,measurable_const.max f.measurable_mk,fun _ => le_max_left _ _,he,
    ⟨(memLp_congr_ae he).mp h.lp,h.lg,h.tan,?_⟩,?_⟩
  · intro v φ hφ
    rw [h.weak v φ hφ]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · exact withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx)

/-- Theorem 7.1. Regularity-controlled recovery without a density floor,
including the additional estimate when an a.e. floor is available. -/
theorem recovery (N : ℕ) {p : X → ℝ} {g : X → V} (h : Sobolev p g)
    (hn : ∀ᵐ x ∂uniform, 0 ≤ p x) (hi : (∫ x, p x ∂uniform) = 1)
    (ht : Matches N (areaLaw p)) :
    1 - chi (areaLaw p) ≤ min 1 (min (Real.sqrt (energy g / eig (nextOdd N)))
      (C₀ * (energy g / eig (N+1)))) ∧
    ∀ k : ℝ, 0 < k → (∀ᵐ x ∂uniform, k ≤ p x) →
      1 - chi (areaLaw p) ≤ energy g / (2*k*eig (nextOdd N)) := by
  obtain ⟨q,hq,h0,he,hq',hl⟩ := density_rep h hn
  rw [hl] at ht ⊢
  rw [integral_congr_ae he] at hi
  obtain ⟨ha,hb⟩ := recoveryL2 hq h0 hi hq'.lp
  obtain ⟨hf,ho⟩ := spectral_gaps N hq' hq h0 ht
  refine ⟨ha.trans (min_le_min le_rfl (min_le_min (Real.sqrt_le_sqrt ho)
    (mul_le_mul_of_nonneg_left hf (by unfold C₀; positivity)))),?_⟩
  intro k hk hp
  have h' : ∀ᵐ x ∂uniform, k ≤ q x := (hp.and he).mono fun _ hx => hx.1.trans_eq hx.2
  refine (hb k hk h').trans ((div_le_div_of_nonneg_right ho (by positivity)).trans ?_)
  rw [div_div,mul_comm (eig _)]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}



lemma insert_coordinate {N : ℕ} (B : Submodule ℝ ScalarL2) (hc : IsClosed (B : Set ScalarL2))
    (f : C(X,ℝ)) (h : ∀ v m, m ≤ N+1 → toH (f * linObs v^m) ∈ B) (b v : V)
    (m : ℕ) (hm : m ≤ N) : toH ((f * linObs b) * linObs v^m) ∈ B := by
  have ht := ((((hasDerivAt_id' (0:ℝ)).smul_const (linObs b)).const_add
    (linObs v)).fun_pow (m+1)).const_mul f
  have he (t : ℝ) : toH (f*(linObs v + t • linObs b)^(m+1)) ∈ B := by
    rw [show linObs v + t • linObs b = linObs (v+t • b) by
      ext; simp [linObs,proj,inner_add_left,real_inner_smul_left]]
    exact h _ _ (by omega)
  have h' := hc.mem_of_tendsto (toH.continuous.continuousAt.tendsto.comp
    ht.tendsto_slope_zero) (Eventually.of_forall fun t => by
      simp only [Function.comp_apply,map_smul,map_sub]
      exact B.smul_mem _ (B.sub_mem (he _) (he _)))
  simp only [zero_smul,add_zero,Nat.add_sub_cancel,one_smul] at h'
  apply (B.smul_mem_iff (show (↑(m+1):ℝ) ≠ 0 by positivity)).mp
  rw [← map_smul, Algebra.smul_def,map_natCast]
  convert h' using 2
  ring

lemma test_polys (N : ℕ) (B : Submodule ℝ ScalarL2) (hc : IsClosed (B : Set ScalarL2))
    (hb : ∀ j ≤ N, ∀ a, Y j a ∈ B) {f : X → ℝ} (hf : f ∈ polys N) :
    toH ⟨f,poly_cont hf⟩ ∈ B := by
  let A := EuclideanSpace.basisFun (Fin 3) ℝ
  have h (s : Finset (Fin 3)) (k : Fin 3 → ℕ) (v : V) (m : ℕ)
      (hm : m + ∑ i ∈ s, k i ≤ N) :
      toH ((∏ i ∈ s, linObs (A i) ^ k i) * linObs v ^ m) ∈ B := by
    induction s using Finset.induction_on generalizing v m with
    | empty =>
      simp only [Finset.sum_empty,add_zero] at hm
      simpa using powers_test v m B (fun j hj => hb j (hj.trans hm))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi] at hm
      rw [Finset.prod_insert hi,mul_comm (linObs _ ^ _)]
      revert hm
      generalize k i = r
      induction r generalizing v m with
      | zero =>
        intro hm
        rw [pow_zero,mul_one]
        exact ih _ _ (by omega)
      | succ r ihr =>
        intro hm
        rw [pow_succ,← mul_assoc]
        exact insert_coordinate (N := m) B hc _ (fun v' m' h' => ihr v' m' (by omega))
          _ _ _ le_rfl
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k,rfl⟩ := hp
    have hh := h Finset.univ (fun i => (k.val i).val) 0 0 (by simpa using k.property)
    rw [pow_zero,mul_one] at hh
    convert hh using 2
    ext x
    simp only [mon,linObs,proj,A,ContinuousMap.prod_apply,ContinuousMap.pow_apply,
      ContinuousMap.coe_mk,EuclideanSpace.basisFun_inner]
  | zero => exact (show toH 0 ∈ B by simp)
  | add p q hp hq h k =>
    exact (show toH (⟨p,poly_cont hp⟩ + ⟨q,poly_cont hq⟩) ∈ B by rw [map_add]; exact B.add_mem h k)
  | smul r p hp h =>
    exact (show toH (r • (⟨p,poly_cont hp⟩ : C(X,ℝ))) ∈ B by rw [map_smul]; exact B.smul_mem r h)

lemma orth_moments {N n : ℕ} (hn : N < n) (a : X) {f : X → ℝ} (hf : f ∈ polys N) :
    (∫ x, mode n a x * f x ∂uniform) = 0 := by
  let l : ScalarL2 →L[ℝ] ℝ := innerSL ℝ (Y n a)
  have hh := test_polys N (LinearMap.ker l.toLinearMap) (isClosed_eq l.continuous continuous_const)
    (fun i hi b => mode_disjoint (ne_of_gt (hi.trans_lt hn)) a b) hf
  change ⟪Y n a,toH ⟨f,poly_cont hf⟩⟫ = 0 at hh
  have he : toH ⟨f,poly_cont hf⟩ = (lpCont (poly_cont hf)).toLp _ := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp uniform _).trans (lpCont (poly_cont hf)).coeFn_toLp.symm
  rw [he,Y,pair_real] at hh
  exact hh


lemma leg_unit (n : ℕ) {z : ℝ} (hz : |z| ≤ 1) : |leg n z| ≤ 1 := by
  have h0 : 0 ≤ 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  have h (i : ℕ) :
      leg i z ^ 2 + (1-z^2) * (slope i z / (i+1:ℝ))^2 ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : leg (i+1) z ^ 2 + (1-z^2) * (slope (i+1) z / (i+1:ℝ))^2 =
          leg i z ^ 2 + (1-z^2) * (slope i z / (i+1:ℝ))^2 := by
        rw [leg_succ,flux,slope_succ]; field_simp; ring
      apply le_trans _ (he.trans_le ih)
      push_cast
      rw [div_pow,div_pow]
      gcongr
      linarith
  nlinarith [h n,mul_nonneg h0 (sq_nonneg (slope n z/(n+1:ℝ))),sq_abs (leg n z)]

lemma mode_unit (n : ℕ) (a y : X) : |mode n a y| ≤ 1 :=
  leg_unit _ (by simpa [proj] using abs_real_inner_le_norm a.val y.val)

lemma mode_norm (n : ℕ) (a : X) :
    (2*n+1:ℝ)*(∫ x, mode n a x ^ 2 ∂uniform) = 1 := by
  have h := zonal_poly a (uni_mul (uni_leg n) (uni_leg n))
  simp only [Pi.mul_apply] at h
  unfold mode
  simp_rw [sq]
  rw [h]
  linarith [leg_norm n]

lemma mode_energy (n : ℕ) (a : X) : (2*n+1:ℝ) * energy (modeGrad n a) = eig n := by
  have h := mode_pair n n a a
  unfold DY Y at h
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,energy_norm,square_norm] at h
  rw [h,mul_left_comm,mode_norm,mul_one]

end AntipodalAffinity
end
