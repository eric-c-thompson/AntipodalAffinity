import AntipodalAffinity.SphericalPolynomials
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real
open scoped Topology

def wave (n : ℕ) (t : ℝ) := cos (n*t)
@[simp] lemma wave_zero (t) : wave 0 t = 1 := by simp [wave]
@[fun_prop] lemma wave_cont (n) : Continuous (wave n) := by unfold wave; fun_prop

lemma wave_mul (i j : ℕ) (t : ℝ) :
    wave i t * wave j t =
    (wave (i+j) t + wave (max i j - min i j) t)/2 := by
  unfold wave
  rcases le_total i j with h|h
  · rw [max_eq_right h,min_eq_left h,Nat.cast_sub h,Nat.cast_add,sub_mul,add_mul,
      cos_add,cos_sub]
    ring
  · rw [max_eq_left h,min_eq_right h,Nat.cast_sub h,Nat.cast_add,sub_mul,add_mul,
      cos_add,cos_sub]
    ring

def arc (f : ℝ → ℝ) := ∫ t in (0:ℝ)..π, f t * sin t

lemma arc_wave (n : ℕ) :
    arc (wave n) = if Even n then 2/(1-(n:ℝ)^2) else 0 := by
  have H (t) : HasDerivAt (fun s => sin (n*s)) (n * cos (n*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (n:ℝ)).sin
  have D (t) : HasDerivAt (wave n) (-(n * sin (n*t))) t := by
    unfold wave
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (n:ℝ)).cos
  have hcos : cos (n*π) = (-1:ℝ)^n := by simpa using cos_nat_mul_pi_sub 0 n
  split
  next he =>
    let F (t : ℝ) := -(wave n t * cos t) - (n:ℝ) * (sin (n*t) * sin t)
    have hF (t) : HasDerivAt F ((1-(n:ℝ)^2) * (wave n t * sin t)) t := by
      convert ((D t).fun_mul (hasDerivAt_cos t)).neg.sub
        (((H t).fun_mul (hasDerivAt_sin t)).const_mul (n:ℝ)) using 1
      simp only [wave]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
      (fun t _ => hF t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul] at h
    have hz : 1-(n:ℝ)^2 ≠ 0 := by
      have hn : (n:ℝ) ≠ 1 := by
        exact_mod_cast (show n ≠ 1 by intro he'; subst n; simp at he)
      nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    simp [F,wave,hcos,he.neg_one_pow] at h
    apply (eq_div_iff hz).mpr
    unfold arc wave
    linarith
  next ho =>
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun t => wave n t * sin t) π
    simp only [wave,mul_sub,cos_nat_mul_pi_sub,(Nat.not_even_iff_odd.mp ho).neg_one_pow,
      one_mul,neg_mul,sin_pi_sub,sub_self,sub_zero,intervalIntegral.integral_neg] at h
    unfold arc wave; linarith

/-- Twice a normalized average annihilating all frequencies 1 through K−1. -/
structure CosineRule (K : ℕ) (L : (ℝ → ℝ) → ℝ) : Prop where
  sub : ∀ {f g}, Continuous f → Continuous g → L (fun t => f t - g t) = L f - L g
  mul : ∀ (r : ℝ) (f), L (fun t => r * f t) = r * L f
  test : ∀ i < K, L (wave i) = if i = 0 then 2 else 0

lemma CosineRule.pair {K : ℕ} {L : (ℝ → ℝ) → ℝ} (h : CosineRule K L)
    {i j : ℕ} (hi : 0 < i) (hk : i+j < K) :
    L (fun t => wave i t * wave j t) = if i = j then 1 else 0 := by
  have he : (fun t => wave i t * wave j t) = fun t =>
      (1/2:ℝ) * (wave (i+j) t - (-1) * wave (max i j - min i j) t) := by
    ext t; rw [wave_mul]; ring
  rw [he,h.mul,h.sub (wave_cont _) (by fun_prop),h.mul,h.test _ hk,
    h.test _ (by omega),if_neg (by omega : i+j ≠ 0)]
  by_cases heq : i = j
  · subst j; norm_num
  · rw [if_neg heq,if_neg (by omega : max i j - min i j ≠ 0)]; norm_num

/-- The cosine weight with m nonconstant terms. -/
def gridW : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m+1,t => gridW m t - (2/((2*((m:ℝ)+1))^2-1)) * wave (2*(m+1)) t

@[fun_prop] lemma gridW_smooth (m : ℕ) : ContDiff ℝ ⊤ (gridW m) := by
  induction m with
  | zero => exact contDiff_const
  | succ m h =>
    change ContDiff ℝ ⊤ (fun t => gridW m t - _ * cos _)
    fun_prop

@[fun_prop] lemma gridW_cont (m) : Continuous (gridW m) := (gridW_smooth m).continuous

lemma coeff_pos (m : ℕ) : 0 < (2*(m+1:ℝ))^2 - 1 := by
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma telescope_W (m : ℕ) :
    1/(2*m+1:ℝ) - 2/((2*(m+1:ℝ))^2-1) = 1/(2*(m+1:ℝ)+1) := by
  rw [show (2*(m+1:ℝ))^2-1 = (2*m+1)*(2*(m+1)+1) by ring]
  field_simp
  ring

lemma gridW_lower (m : ℕ) (t : ℝ) : 1/(2*m+1:ℝ) ≤ gridW m t := by
  induction m with
  | zero => simp [gridW]
  | succ m h =>
    rw [gridW,Nat.cast_succ,← telescope_W]
    have hh := mul_le_mul_of_nonneg_left (show wave (2*(m+1)) t ≤ 1 from cos_le_one _)
      (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (coeff_pos m).le)
    linarith

lemma CosineRule.weight {K : ℕ} {L : (ℝ → ℝ) → ℝ} (h : CosineRule K L)
    (m j : ℕ) (hk : 2*m+j < K) :
    L (fun t => gridW m t * wave j t) = if j ≤ 2*m then arc (wave j) else 0 := by
  induction m with
  | zero =>
    simp only [gridW,one_mul,Nat.mul_zero,zero_add] at *
    rw [h.test j hk]
    by_cases hj : j = 0
    · subst j; norm_num [arc_wave]
    · simp [hj]
  | succ m ih =>
    simp_rw [gridW,sub_mul,mul_assoc]
    rw [h.sub (by fun_prop) (by fun_prop),h.mul,h.pair (by omega) hk,ih (by omega)]
    by_cases he : 2*(m+1) = j
    · subst j
      rw [if_pos rfl,if_pos le_rfl,if_neg (by omega : ¬2*(m+1) ≤ 2*m),
        arc_wave,if_pos (even_two_mul _)]
      push_cast
      rw [show 1 - (2*((m:ℝ)+1))^2 = -((2*((m:ℝ)+1))^2-1) by ring,div_neg]
      ring
    rw [if_neg he,mul_zero,sub_zero]
    split
    next hj => rw [if_pos (by omega)]
    next hj =>
      split
      next hj' =>
        have ho : ¬Even j := by rw [Nat.even_iff]; omega
        rw [arc_wave,if_neg ho]
      next => rfl

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

def stepAngle (K : ℕ) := 2*π/K

lemma step_zero {K d : ℕ} (hd : 0 < d) (hk : d < K) :
    cos (d * stepAngle K) ≠ 1 := by
  have h1 : 0 < (d:ℝ) := by exact_mod_cast hd
  have h2 : (d:ℝ) < K := by exact_mod_cast hk
  have h3 := h1.trans h2
  have hlo : 0 < d * stepAngle K := by unfold stepAngle; positivity
  have hhi : d * stepAngle K < 2*π := by
    unfold stepAngle
    field_simp
    linarith
  by_cases h : d * stepAngle K ≤ π
  · exact (by simpa using (cos_lt_cos_of_nonneg_of_le_pi le_rfl h hlo) : cos _ < 1).ne
  · have hh := cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2*π - d * stepAngle K)
      le_rfl (by linarith) (by linarith)
    simpa using hh.ne

lemma wave_shift (d : ℕ) (t s : ℝ) :
    wave d (t+s) + wave d (t-s) = 2*cos (d*s)*wave d t := by
  simp only [wave,mul_add,mul_sub,cos_add,cos_sub]; ring

lemma grid_shift (K : ℕ) (hK : 0 < K) (f : ℝ → ℝ) (hf : Function.Periodic f (2*π)) :
    (∑ i ∈ Finset.range K, f (i * stepAngle K + stepAngle K)) =
    ∑ i ∈ Finset.range K, f (i * stepAngle K) := by
  have h := (Finset.sum_range_succ' (fun i => f (i*stepAngle K)) K).symm.trans
    (Finset.sum_range_succ (fun i => f (i*stepAngle K)) K)
  have he : (K:ℝ) * stepAngle K = 2*π := by unfold stepAngle; field_simp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_mul,one_mul,he,
    show f (2*π) = f 0 by simpa using hf 0] at h
  exact add_right_cancel h

def gridSum (K : ℕ) (f : ℝ → ℝ) :=
  (2/(K:ℝ)) * ∑ i ∈ Finset.range K, f (i * stepAngle K)

lemma wave_period (d : ℕ) : Function.Periodic (wave d) (2*π) :=
  fun x => by simp [wave,mul_add,cos_add_nat_mul_two_pi]

lemma grid_rule {K : ℕ} (hk : 0 < K) : CosineRule K (gridSum K) := by
  constructor
  · intros; simp [gridSum,Finset.sum_sub_distrib,mul_sub]
  · intros; simp [gridSum,← Finset.mul_sum,mul_left_comm]
  intro d hd
  by_cases h : d = 0
  · rw [if_pos h,h]
    simp [gridSum]
    field_simp
  rw [if_neg h]
  have h1 := grid_shift K hk _ (wave_period d)
  have h2 := grid_shift K hk (fun t => wave d (t - stepAngle K)) (by
    intro t; dsimp; rw [add_sub_right_comm,wave_period d _])
  simp only [add_sub_cancel_right] at h2
  have he := Finset.sum_congr (s₁ := Finset.range K) rfl
    (fun i _ => wave_shift d (i*stepAngle K) (stepAngle K))
  rw [Finset.sum_add_distrib,h1,← h2,← Finset.mul_sum] at he
  have hc := step_zero (Nat.pos_of_ne_zero h) hd
  have hz : (∑ i ∈ Finset.range K, wave d (i*stepAngle K)) = 0 := by
    apply (mul_eq_zero.mp (show (cos (d * stepAngle K) - 1) *
      (∑ i ∈ Finset.range K, wave d (i*stepAngle K)) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hc)
  rw [gridSum,hz,mul_zero]

lemma CosineRule.exact {N : ℕ} {L : (ℝ → ℝ) → ℝ} (h : CosineRule (2*N+1) L)
    {j : ℕ} (hj : j ≤ N) :
    L (fun t => gridW (N/2) t * wave j t) = arc (wave j) := by
  rw [h.weight _ _ (by omega)]
  split
  · rfl
  · rw [arc_wave,if_neg (by rw [Nat.even_iff]; omega)]

theorem grid_moment (N d : ℕ) (hd : d ≤ N) :
    (∑ j ∈ Finset.range (2*N+1), gridW (N/2) (j*stepAngle (2*N+1)) *
      wave d (j*stepAngle (2*N+1))) / (2*N+1:ℝ) =
      (if Even d then 1/(1-(d:ℝ)^2) else 0) := by
  have he := (grid_rule (K := 2*N+1) (by omega)).exact hd
  rw [arc_wave,gridSum] at he
  push_cast at he
  split <;> split at he <;> first | contradiction | (rw [div_eq_mul_inv]; simp only [div_eq_mul_inv] at *; linarith)


def folded (K j : ℕ) := arccos (cos (j * stepAngle K))

lemma fold_low {K j : ℕ} (hK : 0 < K) (hj : 2*j ≤ K) :
    folded K j = j * stepAngle K := by
  apply arccos_cos
  · unfold stepAngle; positivity
  · have hh : 2*(j:ℝ) ≤ K := by exact_mod_cast hj
    unfold stepAngle
    field_simp
    linarith

lemma fold_repr {K j : ℕ} (hj : j < K) :
    ∃ i : ℕ, folded K j = i * stepAngle K := by
  have hK : 0 < K := by omega
  by_cases h : 2*j ≤ K
  · exact ⟨j,fold_low hK h⟩
  refine ⟨K-j,?_⟩
  have he : folded K j = folded K (K-j) := by
    have hc : (K:ℝ) * stepAngle K = 2*π := by unfold stepAngle; field_simp
    rw [folded,folded,Nat.cast_sub hj.le,sub_mul,hc,cos_two_pi_sub]
  rw [he,fold_low hK (by omega)]

/-- The cross-distance minimum for the folded grid is exactly π/K. -/
theorem grid_gap (N : ℕ) :
    let K := 2*N+1
    (∀ i < K, ∀ j < K, π/K ≤ |folded K i + folded K j - π|) ∧
      |folded K 0 + folded K N - π| = π/K := by
  intro K
  have hK : 0 < K := Nat.succ_pos _
  have he : π = K * (π / K) := by field_simp
  have ht : stepAngle K = 2 * (π/K) := by rw [stepAngle]; ring
  constructor
  · intro i hi j hj
    obtain ⟨a,ha⟩ := fold_repr hi
    obtain ⟨b,hb⟩ := fold_repr hj
    rw [ha,hb,ht]
    have hu : 0 < π / K := by positivity
    rcases le_or_gt (a+b) N with h|h
    · apply le_trans _ (neg_le_abs _)
      have hh : 2*((a:ℝ)+b)+1 ≤ K := by
        exact_mod_cast (show 2*(a+b)+1 ≤ K by unfold K; omega)
      linarith [mul_le_mul_of_nonneg_right hh hu.le]
    · apply le_trans _ (le_abs_self _)
      have hh : (K:ℝ)+1 ≤ 2*((a:ℝ)+b) := by
          exact_mod_cast (show K+1 ≤ 2*(a+b) by unfold K; omega)
      linarith [mul_le_mul_of_nonneg_right hh hu.le]
  · rw [fold_low hK (by omega),fold_low hK (by unfold K;omega),ht]
    have h : (0:ℝ)* (2 * (π/K)) + N * (2 * (π/K)) - π = -(π/K) := by
      have hx : (K:ℝ) = 2*N+1 := by unfold K; push_cast; rfl
      linarith [congrArg (fun t => t * (π/K)) hx]
    rw [Nat.cast_zero,h,abs_neg,abs_of_pos (by positivity)]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real
open scoped Topology

lemma cycle_shift {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (s : ℝ) :
    (∫ t in (0:ℝ)..2*π, f (t+s)) = ∫ t in (0:ℝ)..2*π, f t := by
  have he : (∫ t in (0:ℝ)..s, f t) = ∫ t in (2*π)..(2*π+s), f t := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := s) f (2*π)
    simp only [hp _,zero_add] at h
    rwa [add_comm (2*π)]
  rw [intervalIntegral.integral_comp_add_right,zero_add]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0:ℝ) s) (hf.intervalIntegrable s (2*π+s))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0:ℝ) (2*π)) (hf.intervalIntegrable _ (2*π+s))
  linarith

lemma half_cycle {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ t, f (2*π-t) = f t) :
    (∫ t in (0:ℝ)..2*π, f t) = 2 * ∫ t in (0:ℝ)..π, f t := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2*π)
  simp only [he,sub_zero,show 2*π-π = π by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) π)
    (hf.intervalIntegrable _ (2*π)),← h,two_mul]

lemma repeated_cos {b : ℝ → ℝ} (hb : Continuous b) (K : ℕ) (hk : 0 < K) :
    (∫ t in (0:ℝ)..π, b (wave K t)) = ∫ t in (0:ℝ)..π, b (cos t) := by
  have hh (j : ℕ) : (∫ t in (0:ℝ)..2*π, b (wave j t)) =
      2 * ∫ t in (0:ℝ)..π, b (wave j t) := by
    refine half_cycle (by fun_prop) (fun t => ?_)
    unfold wave
    rw [mul_sub,sub_eq_add_neg,add_comm,cos_add_nat_mul_two_pi,cos_neg]
  have hi (j : ℕ) : (∫ t in (0:ℝ)..(j:ℝ)*(2*π), b (cos t)) =
      (j:ℝ)*(∫ t in (0:ℝ)..2*π, b (cos t)) := by
    induction j with
    | zero => simp
    | succ j h =>
      rw [Nat.cast_succ,add_mul,one_mul,← intervalIntegral.integral_add_adjacent_intervals
        ((show Continuous (fun t => b (cos t)) from hb.comp continuous_cos).intervalIntegrable (0:ℝ) (j*(2*π)))
        ((show Continuous (fun t => b (cos t)) from hb.comp continuous_cos).intervalIntegrable _ _)]
      have hr := intervalIntegral.integral_comp_add_right (a := 0) (b := 2*π)
        (fun t => b (cos t)) (j*(2*π))
      simp only [cos_add_nat_mul_two_pi,zero_add] at hr
      simp only [h,add_comm ((j:ℝ)*(2*π)) (2*π),← hr]
      ring
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2*π)
    (fun t => b (cos t)) (show (K:ℝ) ≠ 0 by positivity)
  rw [mul_zero,hi,smul_eq_mul,inv_mul_cancel_left₀ (by positivity)] at h
  have h1 := half_cycle (show Continuous (fun t => b (cos t)) by fun_prop)
    (fun t => by rw [cos_two_pi_sub])
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (((hh K).symm.trans h).trans h1)


def periodicMean (K : ℕ) (b f : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..π, b (wave K t) * f t

lemma periodic_rule {b : ℝ → ℝ} (hb : Continuous b)
    (hm : (∫ t in (0:ℝ)..π, b (cos t)) = 2) (K : ℕ) (hk : 0 < K) :
    CosineRule K (periodicMean K b) := by
  constructor
  · intro f g hf hg
    unfold periodicMean
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · intro r f
    unfold periodicMean
    simp_rw [mul_left_comm (b _) r,intervalIntegral.integral_const_mul]
  intro d hd
  by_cases h : d = 0
  · subst d; simpa [periodicMean,repeated_cos hb K hk] using hm
  rw [if_neg h]
  let f (t) := b (wave K t)*wave d t
  have hf : Continuous f := by unfold f; fun_prop
  have hp : Function.Periodic f (2*π) := by
    intro t
    unfold f; rw [wave_period K _,wave_period d _]
  have he : ∀ t, f (2*π-t) = f t := by
    have ha (n : ℕ) (x : ℝ) : wave n (2*π-x) = wave n x := by
      unfold wave
      rw [mul_sub,sub_eq_add_neg,add_comm,cos_add_nat_mul_two_pi,cos_neg]
    intro t; unfold f; rw [ha,ha]
  let s := stepAngle K
  have hs : K * s = 2 * π := by unfold s stepAngle; field_simp
  have hs' (t) : f (t+s)+f (t + -s) = (2*cos (d*s))*f t := by
    unfold f
    have h1 : wave K (t+s) = wave K t := by rw [wave,mul_add,hs,cos_add_two_pi];rfl
    have h2 : wave K (t-s) = wave K t := by rw [wave,mul_sub,hs,cos_sub_two_pi];rfl
    rw [← sub_eq_add_neg,h1,h2,← mul_add,wave_shift];ring
  have hx := congrArg (fun q : ℝ → ℝ => ∫ t in (0:ℝ)..2*π, q t) (funext hs')
  dsimp only at hx
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    cycle_shift hf hp,cycle_shift hf hp,intervalIntegral.integral_const_mul,half_cycle hf he] at hx
  change (∫ t in (0:ℝ)..π, f t) = 0
  exact (mul_eq_zero.mp (show (cos (d*s)-1)*(∫ t in (0:ℝ)..π, f t) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr (step_zero (Nat.pos_of_ne_zero h) hd))

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

lemma sine_nat (m : ℕ) (t : ℝ) : |sin (m*t)| ≤ m * |sin t| := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)).trans h)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

lemma coeff_four (m : ℕ) :
    2/((2*(m+1:ℝ))^2-1)*(2*(m+1:ℝ))^2 ≤ 4 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (coeff_pos m)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma gridW_small (m : ℕ) (t : ℝ) :
    gridW m t ≤ 1/(2*m+1:ℝ) + 4*m*sin t^2 := by
  induction m with
  | zero => simp [gridW]
  | succ m h =>
    let A := 2/((2*(m+1:ℝ))^2-1)
    have ha : 0 < A := div_pos (by norm_num) (coeff_pos m)
    have he : 1-wave (2*(m+1)) t = 2*sin ((↑(m+1):ℝ)*t)^2 := by
      unfold wave
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,cos_two_mul]
      linarith [sin_sq_add_cos_sq ((↑(m+1):ℝ)*t)]
    have hx : A*(1-wave (2*(m+1)) t) ≤ 4*sin t^2 := by
      rw [he]
      have hi := pow_le_pow_left₀ (abs_nonneg _) (sine_nat (m+1) t) 2
      rw [sq_abs,mul_pow,sq_abs,Nat.cast_succ] at hi
      have hh : A*(2*(m+1:ℝ))^2 ≤ 4 := coeff_four m
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hi ha.le,
        mul_le_mul_of_nonneg_right hh (sq_nonneg (sin t)),sq_nonneg (sin t)]
    rw [gridW,Nat.cast_succ,← telescope_W]
    unfold A at hx; linarith

lemma gridW_tail (t : ℝ) (m r : ℕ) (hr : r ≤ m) :
    gridW m t + 1/(2*m+1:ℝ) ≤ gridW r t + 1/(2*r+1:ℝ) := by
  induction m,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ h =>
    have hh := mul_le_mul_of_nonneg_left (show -1 ≤ wave (2*(m+1)) t from neg_one_le_cos _)
      (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (coeff_pos m).le)
    rw [gridW,Nat.cast_succ,← telescope_W]
    linarith

lemma gridW_upper {N : ℕ} {t : ℝ} (hs : 0 < sin t) (h : 1 ≤ 2*(2*N+1:ℝ)*sin t) :
    gridW (N/2) t ≤ 16*sin t := by
  let r := min (N/2) ⌊1/sin t⌋₊
  have hr : (r:ℝ)*sin t ≤ 1 := by
    rw [← le_div_iff₀ hs]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hu : 1/(2*r+1:ℝ) ≤ 6*sin t := by
    rw [div_le_iff₀ (by positivity)]
    unfold r
    rcases le_total (N/2) ⌊1/sin t⌋₊ with ha|ha
    · rw [min_eq_left ha]
      have hh : 2*(2*N+1:ℝ) ≤ 6*(2*(↑(N/2):ℝ)+1) := by
        exact_mod_cast (show 2*(2*N+1) ≤ 6*(2*(N/2)+1) by omega)
      linarith [mul_le_mul_of_nonneg_right hh hs.le]
    · rw [min_eq_right ha]
      have hx := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (1/sin t))
      linarith [sin_le_one t]
  have he := gridW_tail t (N/2) r (min_le_left _ _)
  have hn : 0 < 1/(2*(↑(N/2):ℝ)+1) := by positivity
  linarith [gridW_small r t,mul_le_mul_of_nonneg_right hr hs.le]

lemma gridW_deriv (m : ℕ) (t : ℝ) :
    |deriv (gridW m) t| ≤ 4*m*|sin t| := by
  induction m with
  | zero =>
    rw [show gridW 0 = fun _ => (1:ℝ) from rfl]
    simp
  | succ m h =>
    let K : ℝ := 2*(m+1:ℝ)
    let A := 2/(K^2-1)
    have ha : 0 < A := div_pos (by norm_num) (coeff_pos m)
    have hk : 0 < K := by unfold K;positivity
    have he : gridW (m+1) = fun x => gridW m x - A * cos (K*x) := by
      ext; rw [gridW,wave];push_cast;rfl
    have hd := (((gridW_smooth m).differentiable (by simp) t).hasDerivAt.fun_sub
      (((hasDerivAt_id' t).const_mul K).cos.const_mul A)).deriv
    rw [he,hd]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos ha,abs_mul,abs_neg,abs_mul,abs_of_pos hk,abs_one,mul_one,Nat.cast_succ]
    have hx : |sin (K*t)| ≤ K*|sin t| := by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,K] using sine_nat (2*(m+1)) t
    have hh : A*K^2 ≤ 4 := coeff_four m
    nlinarith [mul_le_mul_of_nonneg_left hx (mul_pos ha hk).le,
      mul_le_mul_of_nonneg_right hh (abs_nonneg (sin t))]
end AntipodalAffinity
end
