import AntipodalAffinity.MomentRange
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Topology Asymptotics

def binary (b : ℝ) := Real.sqrt (1 - b ^ 2)

/-- Section 8. The discrete comparison is the actual reversal affinity. -/
theorem binary_eq (x : Sphere d) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    chi (blend ((1+b)/2) (Measure.dirac x) (Measure.dirac (antipode x))) = binary b := by
  classical
  let a := (1+b)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hl : a ≤ 1 := by unfold a; linarith
  let P := blend a (Measure.dirac x) (Measure.dirac (antipode x))
  haveI hp : IsProbabilityMeasure P := blend_prob ha hl _ _
  have hn : x ≠ antipode x := by
    intro h
    have he : x.val = -x.val := congrArg Subtype.val h
    have hz : (2:ℝ) • x.val = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    have hx := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa [hx] using unit_norm x
  let A : Finset (Sphere d) := {x, antipode x}
  have hA : ∀ᵐ y ∂P, y ∈ A := by
    apply blend_ae
    · rw [ae_dirac_eq]; simp [A]
    · rw [ae_dirac_eq]; simp [A]
  have hB : ∀ᵐ y ∂reversal P, y ∈ A := by
    apply (ae_map_iff continuous_antipode.measurable.aemeasurable A.measurableSet).mpr
    filter_upwards [hA] with y hy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [A]
  change chi P = _
  rw [finite_chi P hA hB]
  have h1 : P.real {x} = a := by
    unfold P
    rw [blend_mass _ _ ha hl]
    simp [measureReal_def, Ne.symm hn]
  have h2 : P.real {antipode x} = 1-a := by
    unfold P
    rw [blend_mass _ _ ha hl]
    simp [measureReal_def, hn]
  rw [Finset.sum_pair hn, antipode_twice, h1, h2, mul_comm (1-a), ← two_mul]
  unfold binary
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  unfold a
  ring

lemma binary_expansion :
    (fun b : ℝ => binary b - (1 - b ^ 2 / 2)) =O[𝓝[>] 0] fun b => b ^ 4 := by
  apply IsBigO.of_bound 1
  have he : ∀ᶠ b : ℝ in 𝓝[>] 0, b < 1 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [he, self_mem_nhdsWithin] with b hb hb'
  have hpos : 0 < b := hb'
  have h : binary b ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hh : 0 ≤ binary b := Real.sqrt_nonneg _
  have hk : 1 - binary b ≤ b ^ 2 := by nlinarith
  have hq : 0 ≤ 1 - binary b := by nlinarith
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (show 0 ≤ b ^ 4 by positivity)]
  apply abs_le.mpr
  constructor <;> nlinarith [pow_le_pow_left₀ hq hk 2]

def tensor (P : Measure (Sphere 3)) [IsProbabilityMeasure P] :
    Space 3 →L[ℝ] Space 3 := LinearMap.toContinuousLinearMap (moment P)
def isotropic : Space 3 →L[ℝ] Space 3 := (1/3 : ℝ) • (1 : Space 3 →L[ℝ] Space 3)

lemma near_score (P : Measure (Sphere 3)) [IsProbabilityMeasure P]
    (he : ‖tensor P - isotropic‖ < 1/6) :
    |score P - 3 * ‖mean P‖ ^ 2| ≤ 18 * ‖tensor P - isotropic‖ * ‖mean P‖ ^ 2 := by
  let D := tensor P - isotropic
  have heq : D (q P) = mean P - (1/3 : ℝ) • q P := by
    change moment P (q P) - (1/3 : ℝ) • q P = _
    rw [moment_q]
  have hn := D.le_opNorm (q P)
  have hq : ‖q P‖ ≤ 6 * ‖mean P‖ := by
    have h := norm_sub_le (mean P) (D (q P))
    rw [show mean P - D (q P) = (1/3 : ℝ) • q P by rw [heq, sub_sub_cancel],
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/3)] at h
    change ‖D‖ < 1/6 at he
    nlinarith [mul_le_mul_of_nonneg_right he.le (norm_nonneg (q P))]
  have hh : score P - 3 * ‖mean P‖ ^ 2 = -3 * ⟪D (q P), mean P⟫ := by
    rw [heq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, score]
    ring
  rw [hh, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<3)]
  calc
    _ ≤ 3 * ((‖D‖ * (6 * ‖mean P‖)) * ‖mean P‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (hn.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by unfold D; ring

/-- Equation (29). The one-sided estimate uses an explicit little-o remainder. -/
theorem nearRest (P : ℝ → Measure (Sphere 3)) [∀ b, IsProbabilityMeasure (P b)]
    (hb : ∀ᶠ b in 𝓝[>] 0, ‖mean (P b)‖ = b)
    (hm : Tendsto (fun b => tensor (P b)) (𝓝[>] 0) (𝓝 isotropic)) :
    ((fun b => score (P b) - 3 * b ^ 2) =o[𝓝[>] 0] fun b => b ^ 2) ∧
    (∃ r : ℝ → ℝ, (r =o[𝓝[>] 0] fun b => b ^ 2) ∧
      ∀ᶠ b in 𝓝[>] 0, chi (P b) ≤ 1 - (3/2) * b ^ 2 + r b) ∧
    ((fun b => binary b - (1 - b ^ 2 / 2)) =O[𝓝[>] 0] fun b => b ^ 4) := by
  have ht : Tendsto (fun b => ‖tensor (P b) - isotropic‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hm.sub_const isotropic).norm
  have hsmall : (fun b => score (P b) - 3 * b ^ 2) =o[𝓝[>] 0] fun b => b ^ 2 := by
    apply IsLittleO.of_bound
    intro c hc
    filter_upwards [hb, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6)),
      ht.eventually (gt_mem_nhds (show 0 < c / 18 by positivity))] with b h1 h2 h3
    have h := near_score (P b) h2
    rw [h1] at h
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b)]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b))
  refine ⟨hsmall, ⟨_, hsmall.const_mul_left (-1/2 : ℝ), ?_⟩, binary_expansion⟩
  filter_upwards with b
  nlinarith [deficit_nonneg (P b), sq_nonneg (1 - chi (P b))]


/-- The pseudoinverse score in the expansion is the ordinary inverse
quadratic form throughout a right neighborhood of zero. -/
theorem near_inverse (P : ℝ → Measure (Sphere 3)) [∀ b, IsProbabilityMeasure (P b)]
    (hm : Tendsto (fun b => tensor (P b)) (𝓝[>] 0) (𝓝 isotropic)) :
    ∀ᶠ b in 𝓝[>] 0, ∃ e : Space 3 ≃ₗ[ℝ] Space 3,
      e.toLinearMap = moment (P b) ∧ score (P b) = ⟪e.symm (mean (P b)),mean (P b)⟫ := by
  have ht : Tendsto (fun b => ‖tensor (P b) - isotropic‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hm.sub_const isotropic).norm
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))] with b hb
  have hi : Function.Injective (moment (P b)) := by
    intro x y he
    by_contra h
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hl := (tensor (P b) - isotropic).le_opNorm (x-y)
    change ‖moment (P b) (x-y) - (1/3 : ℝ) • (x-y)‖ ≤ _ at hl
    rw [map_sub,he,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<1/3)] at hl
    exact (mul_lt_mul_of_pos_right hb hn).not_ge hl
  let e := LinearEquiv.ofInjectiveEndo (moment (P b)) hi
  have he : e (q (P b)) = mean (P b) := moment_q _
  refine ⟨e,rfl,?_⟩
  rw [show e.symm (mean (P b)) = q (P b) from (e.symm_apply_eq.mpr he.symm)]
  rfl

end AntipodalAffinity
end
