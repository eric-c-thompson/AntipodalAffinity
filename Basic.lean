import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := ↥(Metric.sphere (0 : Space d) 1)

@[simp] theorem unit_norm (x : Sphere d) : ‖x.val‖ = 1 := by
  simp

def antipode (x : Sphere d) : Sphere d := ⟨-x.val, by simp⟩

@[simp] theorem antipode_val (x : Sphere d) : (antipode x).val = -x.val := rfl
@[simp] theorem antipode_twice (x : Sphere d) : antipode (antipode x) = x := by
  ext; simp

@[fun_prop] theorem continuous_antipode : Continuous (antipode (d := d)) :=
  continuous_subtype_val.neg.subtype_mk _

def proj (v : Space d) (x : Sphere d) : ℝ := ⟪v, x.val⟫
@[fun_prop] lemma continuous_proj (v : Space d) : Continuous (proj v) :=
  continuous_const.inner continuous_subtype_val

@[simp] lemma proj_neg (v : Space d) (x : Sphere d) :
    proj v (antipode x) = -proj v x := by simp [proj]

variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

lemma intCont {E : Type} [NormedAddCommGroup E] {f : Sphere d → E}
    (hf : Continuous f) : Integrable f P :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def reversal := P.map antipode

instance reversal_prob : IsProbabilityMeasure (reversal P) :=
  Measure.isProbabilityMeasure_map continuous_antipode.measurable.aemeasurable

def symmMeasure := (2 : ℝ≥0∞)⁻¹ • (P + reversal P)

instance symm_prob : IsProbabilityMeasure (symmMeasure P) := by
  constructor
  simp only [symmMeasure, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    measure_univ, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

omit [IsProbabilityMeasure P] in
lemma intReverse {f : Sphere d → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂reversal P = ∫ x, f (antipode x) ∂P :=
  integral_map continuous_antipode.measurable.aemeasurable hf.aestronglyMeasurable

lemma intSymm {f : Sphere d → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂symmMeasure P = ((∫ x, f x ∂P) + ∫ x, f (antipode x) ∂P) / 2 := by
  rw [symmMeasure, integral_smul_measure, integral_add_measure (intCont P hf)
    (intCont (reversal P) hf), intReverse P hf]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

def density {α : Type} [MeasurableSpace α] (μ ν : Measure α) (x : α) : ℝ :=
  (μ.rnDeriv ν x).toReal

def affinity {α : Type} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  let S := (2 : ℝ≥0∞)⁻¹ • (μ + ν)
  ∫ x, Real.sqrt (density μ S x * density ν S x) ∂S

def chi := affinity P (reversal P)

def bias (x : Sphere d) := density P (symmMeasure P) x - 1

def overlap (x : Sphere d) := Real.sqrt (1 - bias P x ^ 2)

lemma density_sum :
    ∀ᵐ x ∂symmMeasure P, density P (symmMeasure P) x +
      density (reversal P) (symmMeasure P) x = 2 := by
  have he : P + reversal P = (2 : ℝ≥0∞) • symmMeasure P := by
    rw [symmMeasure, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]
  have h := Measure.rnDeriv_add P (reversal P) (symmMeasure P)
  rw [he] at h
  filter_upwards [h, Measure.rnDeriv_smul_left_of_ne_top (symmMeasure P) (symmMeasure P)
    (show (2 : ℝ≥0∞) ≠ ∞ by norm_num), Measure.rnDeriv_self (symmMeasure P),
    Measure.rnDeriv_lt_top P (symmMeasure P),
    Measure.rnDeriv_lt_top (reversal P) (symmMeasure P)] with x ha hb hc hd he'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, mul_one] at ha hb
  unfold density
  rw [← ENNReal.toReal_add hd.ne he'.ne, ← ha, hb]
  norm_num

lemma abs_bias : ∀ᵐ x ∂symmMeasure P, |bias P x| ≤ 1 := by
  filter_upwards [density_sum P] with x hx
  unfold bias density at *
  exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := P.rnDeriv (symmMeasure P) x)],
    by linarith [ENNReal.toReal_nonneg (a := (reversal P).rnDeriv (symmMeasure P) x)]⟩

lemma overlap_sq : ∀ᵐ x ∂symmMeasure P, overlap P x ^ 2 = 1 - bias P x ^ 2 := by
  filter_upwards [abs_bias P] with x hx
  exact Real.sq_sqrt (by nlinarith [sq_abs (bias P x), abs_nonneg (bias P x)])

lemma chi_eq : chi P = ∫ x, overlap P x ∂symmMeasure P := by
  apply integral_congr_ae
  filter_upwards [density_sum P] with x hx
  change Real.sqrt (density P (symmMeasure P) x * density (reversal P) (symmMeasure P) x) =
    Real.sqrt (1 - (density P (symmMeasure P) x - 1) ^ 2)
  rw [show density (reversal P) (symmMeasure P) x = 2 - density P (symmMeasure P) x by linarith]
  ring_nf


omit [IsProbabilityMeasure P] in
lemma ac_symm : P ≪ symmMeasure P :=
  (Measure.absolutelyContinuous_of_le (show P ≤ P + reversal P from fun s => by rw [Measure.add_apply]; exact le_self_add)).trans
    (Measure.absolutelyContinuous_smul (by norm_num))

omit [IsProbabilityMeasure P] in
lemma measurable_bias : Measurable (bias P) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub measurable_const

omit [IsProbabilityMeasure P] in
lemma measurable_overlap : Measurable (overlap P) :=
  (measurable_const.sub ((measurable_bias P).pow_const 2)).sqrt

lemma overlap_bounds : ∀ᵐ x ∂symmMeasure P, 0 ≤ overlap P x ∧ overlap P x ≤ 1 := by
  filter_upwards [overlap_sq P] with x hx
  exact ⟨Real.sqrt_nonneg _, by nlinarith [sq_nonneg (bias P x)]⟩

lemma intBias : Integrable (bias P) (symmMeasure P) :=
  (integrable_const (1 : ℝ)).mono' (measurable_bias P).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using abs_bias P)

lemma intOverlap : Integrable (overlap P) (symmMeasure P) := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_overlap P).aestronglyMeasurable
  filter_upwards [overlap_bounds P] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

lemma intBiasSq : Integrable (fun x => bias P x ^ 2) (symmMeasure P) := by
  apply (integrable_const (1 : ℝ)).mono' ((measurable_bias P).pow_const 2).aestronglyMeasurable
  filter_upwards [abs_bias P] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

lemma intOverlapSq : Integrable (fun x => overlap P x ^ 2) (symmMeasure P) :=
  ((integrable_const (1 : ℝ)).sub (intBiasSq P)).congr (by filter_upwards [overlap_sq P] with x hx using hx.symm)

lemma intBiasMul {f : Sphere d → ℝ} (hf : Continuous f) :
    Integrable (fun x => bias P x * f x) (symmMeasure P) := by
  apply (intCont (symmMeasure P) hf).mono ((measurable_bias P).aestronglyMeasurable.mul
    hf.aestronglyMeasurable)
  filter_upwards [abs_bias P] with x hx
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

lemma bias_integral {f : Sphere d → ℝ} (hf : Continuous f) :
    ∫ x, bias P x * f x ∂symmMeasure P = (∫ x, f x ∂P) - ∫ x, f x ∂symmMeasure P := by
  have ht := (integrable_rnDeriv_smul_iff (ac_symm P)).mpr (intCont P hf)
  simp only [bias, density, ← smul_eq_mul, sub_smul, one_smul]
  rw [integral_sub ht (intCont _ hf), integral_rnDeriv_smul (ac_symm P)]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

/-- Project the target onto the image, then remove the kernel component of
a preimage. This is the minimum-norm least-squares definition of M⁺b. -/
def pinv (M : Module.End ℝ (Space d)) (b : Space d) : Space d :=
  let y := (LinearMap.range M).starProjection b
  let x := Classical.choose (show ∃ x, M x = y from
    (LinearMap.range M).starProjection_apply_mem b)
  x - (LinearMap.ker M).starProjection x

lemma pinv_spec (M : Module.End ℝ (Space d)) (b : Space d) :
    M (pinv M b) = (LinearMap.range M).starProjection b ∧
      pinv M b ∈ (LinearMap.ker M)ᗮ := by
  unfold pinv
  dsimp only
  refine ⟨?_, Submodule.sub_starProjection_mem_orthogonal _⟩
  rw [map_sub, LinearMap.mem_ker.mp ((LinearMap.ker M).starProjection_apply_mem _), sub_zero]
  exact Classical.choose_spec (show ∃ x, M x = (LinearMap.range M).starProjection b from
    (LinearMap.range M).starProjection_apply_mem b)

variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

def mean : Space d := ∫ x, x.val ∂P

def moment : Module.End ℝ (Space d) where
  toFun v := ∫ x, proj v x • x.val ∂P
  map_add' v w := by
    simp only [proj, inner_add_left, add_smul]
    exact integral_add (intCont P (by fun_prop)) (intCont P (by fun_prop))
  map_smul' r v := by
    simp only [proj, real_inner_smul_left, mul_smul, RingHom.id_apply]
    exact integral_smul _ _

def q := pinv (moment P) (mean P)
def score := ⟪q P, mean P⟫
def radius := Real.sqrt (score P)
def ceiling := Real.sqrt (1 - score P)

lemma first (v : Space d) : (∫ x, proj v x ∂P) = ⟪v, mean P⟫ :=
  (innerSL ℝ v).integral_comp_comm (intCont P continuous_subtype_val)

lemma second (v w : Space d) :
    (∫ x, proj v x * proj w x ∂P) = ⟪w, moment P v⟫ := by
  have h := (innerSL ℝ w).integral_comp_comm
    (intCont P ((continuous_proj v).smul continuous_subtype_val))
  simpa only [innerSL_apply, real_inner_smul_right, proj] using h

lemma secondSq (v : Space d) :
    (∫ x, proj v x ^ 2 ∂P) = ⟪v, moment P v⟫ := by
  simp only [sq, second]

lemma symmetric : (moment P).IsSymmetric := by
  intro v w
  rw [real_inner_comm, ← second, ← second]
  simp only [mul_comm]

lemma mean_mem : mean P ∈ LinearMap.range (moment P) := by
  rw [← (LinearMap.range (moment P)).orthogonal_orthogonal, (symmetric P).orthogonal_range]
  intro v hv
  have h : ∫ x, proj v x ^ 2 ∂P = 0 := by
    rw [secondSq, LinearMap.mem_ker.mp hv, inner_zero_right]
  have z := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (proj v x))
    (intCont P ((continuous_proj v).pow 2))).mp h
  rw [← first]
  apply integral_eq_zero_of_ae
  filter_upwards [z] with x hx using sq_eq_zero_iff.mp hx

lemma moment_q : moment P (q P) = mean P :=
  (pinv_spec _ _).1.trans (Submodule.starProjection_eq_self_iff.mpr (mean_mem P))

lemma score_eq : (∫ x, proj (q P) x ^ 2 ∂P) = score P := by
  rw [secondSq, moment_q]; rfl

lemma score_nonneg : 0 ≤ score P := by
  rw [← score_eq]
  exact integral_nonneg fun _ => sq_nonneg _

lemma symm_proj_sq (v : Space d) :
    (∫ x, proj v x ^ 2 ∂symmMeasure P) = ⟪v, moment P v⟫ := by
  rw [intSymm P ((continuous_proj v).pow 2)]
  simp only [proj_neg, neg_sq, secondSq]
  ring

lemma mixed (v : Space d) :
    (∫ x, bias P x * proj v x ∂symmMeasure P) = ⟪v, mean P⟫ := by
  rw [bias_integral P (continuous_proj v), intSymm P (continuous_proj v)]
  simp only [proj_neg, integral_neg, first]
  ring

end AntipodalAffinity
end
