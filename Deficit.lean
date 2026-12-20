import AntipodalAffinity.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

def err (x : Sphere d) := (bias P x - proj (q P) x) ^ 2

def variance {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :=
  (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2

lemma intErr : Integrable (err P) (symmMeasure P) := by
  have hv := continuous_proj (q P)
  refine (((intBiasSq P).sub ((intBiasMul P hv).const_mul 2)).add
    (intCont (symmMeasure P) (hv.pow 2))).congr ?_
  filter_upwards with x
  simp only [Pi.add_apply, Pi.sub_apply, err]
  ring

lemma error_eq :
    (∫ x, err P x ∂symmMeasure P) = (∫ x, bias P x ^ 2 ∂symmMeasure P) - score P := by
  have hv := continuous_proj (q P)
  simp only [err, sub_sq, mul_assoc]
  rw [integral_add ((intBiasSq P).sub' ((intBiasMul P hv).const_mul 2))
    (intCont (symmMeasure P) (hv.pow 2)), integral_sub (intBiasSq P)
      ((intBiasMul P hv).const_mul 2), integral_const_mul, mixed, symm_proj_sq, moment_q]
  unfold score
  ring

lemma integral_g_sq :
    (∫ x, overlap P x ^ 2 ∂symmMeasure P) = 1 - ∫ x, bias P x ^ 2 ∂symmMeasure P := by
  rw [integral_congr_ae (show (fun x => overlap P x ^ 2) =ᵐ[symmMeasure P]
      (fun x => 1 - bias P x ^ 2) from overlap_sq P),
    integral_sub (integrable_const _) (intBiasSq P)]
  simp

lemma centered (a : ℝ) :
    Integrable (fun x => (overlap P x - a) ^ 2) (symmMeasure P) ∧
    (∫ x, (overlap P x - a) ^ 2 ∂symmMeasure P) =
    (∫ x, overlap P x ^ 2 ∂symmMeasure P) - 2 * a * chi P + a ^ 2 := by
  have e : ∀ x, (overlap P x - a) ^ 2 = overlap P x ^ 2 - 2 * a * overlap P x + a ^ 2 :=
    fun x => by ring
  simp only [e]
  have h := (intOverlapSq P).sub' ((intOverlap P).const_mul (2 * a))
  refine ⟨h.add (integrable_const _), ?_⟩
  rw [integral_add h (integrable_const _), integral_sub (intOverlapSq P)
    ((intOverlap P).const_mul _), integral_const_mul, ← chi_eq]
  simp

lemma chi_nonneg : 0 ≤ chi P := by
  rw [chi_eq]
  exact integral_nonneg fun _ => Real.sqrt_nonneg _

lemma variance_eq : variance (symmMeasure P) (overlap P) =
    ∫ x, (overlap P x - chi P) ^ 2 ∂symmMeasure P := by
  rw [(centered P _).2, variance, ← chi_eq]
  ring

/-- Theorem 3.1, exact nonnegative decomposition. -/
theorem exactDeficit :
    1 - score P - chi P ^ 2 =
    (∫ x, err P x ∂symmMeasure P) + variance (symmMeasure P) (overlap P) ∧
    0 ≤ (∫ x, err P x ∂symmMeasure P) ∧ 0 ≤ variance (symmMeasure P) (overlap P) := by
  refine ⟨?_, integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  · rw [error_eq, variance, integral_g_sq, ← chi_eq]
    ring
  · rw [variance_eq]
    exact integral_nonneg fun _ => sq_nonneg _

lemma deficit_nonneg : 0 ≤ 1 - score P - chi P ^ 2 := by
  rw [(exactDeficit P).1]
  exact add_nonneg (exactDeficit P).2.1 (exactDeficit P).2.2

lemma score_le : score P ≤ 1 := by nlinarith [deficit_nonneg P]
lemma radius_sq : radius P ^ 2 = score P := Real.sq_sqrt (score_nonneg P)
lemma ceiling_sq : ceiling P ^ 2 = 1 - score P :=
  Real.sq_sqrt (sub_nonneg.mpr (score_le P))
lemma upper : chi P ≤ ceiling P := by
  have : 0 ≤ ceiling P := Real.sqrt_nonneg _
  nlinarith [deficit_nonneg P, ceiling_sq P]


/-- Theorem 3.1, equality on the two sections, including both endpoint cases. -/
theorem equality_iff : chi P = ceiling P ↔
    ∀ᵐ x ∂symmMeasure P, bias P x = proj (q P) x ∧ |proj (q P) x| = radius P := by
  constructor
  · intro he
    obtain ⟨hd, hp, hv⟩ := exactDeficit P
    rw [he, ceiling_sq] at hd
    have hz : ∫ x, err P x ∂symmMeasure P = 0 := by nlinarith [ceiling_sq P]
    have hz' : variance (symmMeasure P) (overlap P) = 0 := by nlinarith [ceiling_sq P]
    rw [variance_eq] at hz'
    have he1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (intErr P)).mp hz
    have he2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      (centered P (chi P)).1).mp hz'
    filter_upwards [he1, he2, overlap_sq P] with x h1 h2 hx
    have hb := sub_eq_zero.mp (sq_eq_zero_iff.mp (show (bias P x - proj (q P) x)^2 = 0 from h1))
    have hg := sub_eq_zero.mp (sq_eq_zero_iff.mp (show (overlap P x - chi P)^2 = 0 from h2))
    refine ⟨hb, (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩
    rw [sq_abs, ← hb, Real.sq_sqrt (score_nonneg P)]
    rw [hg, he, ceiling_sq] at hx
    linarith
  · intro he
    rw [chi_eq]
    have h : overlap P =ᵐ[symmMeasure P] fun _ => ceiling P := by
      filter_upwards [he] with x hx
      unfold overlap ceiling
      rw [hx.1, ← sq_abs, hx.2, radius_sq]
    rw [integral_congr_ae h]
    simp

theorem section_support (he : chi P = ceiling P) :
    ∀ᵐ x ∂symmMeasure P, proj (q P) x = radius P ∨ proj (q P) x = -radius P :=
  ((equality_iff P).mp he).mono fun _ hx => (abs_eq (Real.sqrt_nonneg _)).mp hx.2

omit [IsProbabilityMeasure P] in
lemma reversal_ac : reversal P ≪ symmMeasure P :=
  (Measure.absolutelyContinuous_of_le (show reversal P ≤ P + reversal P from
    fun s => by rw [Measure.add_apply]; exact le_add_self)).trans
      (Measure.absolutelyContinuous_smul (by norm_num))

lemma symmetric_iff_bias : P = reversal P ↔ ∀ᵐ x ∂symmMeasure P, bias P x = 0 := by
  constructor
  · intro h
    filter_upwards [density_sum P] with x hx
    have he := congrArg (fun μ => density μ (symmMeasure P) x) h
    unfold bias
    dsimp only at he
    linarith
  · intro h
    have he : P.rnDeriv (symmMeasure P) =ᵐ[symmMeasure P]
        (reversal P).rnDeriv (symmMeasure P) := by
      filter_upwards [h, density_sum P, Measure.rnDeriv_lt_top P (symmMeasure P),
        Measure.rnDeriv_lt_top (reversal P) (symmMeasure P)] with x h1 h2 h3 h4
      apply (ENNReal.toReal_eq_toReal_iff' h3.ne h4.ne).mp
      unfold bias density at h1
      unfold density at h2
      linarith
    have hh := withDensity_congr_ae he
    rwa [Measure.withDensity_rnDeriv_eq _ _ (ac_symm P),
      Measure.withDensity_rnDeriv_eq _ _ (reversal_ac P)] at hh

theorem zero_drift (hs : radius P = 0) : chi P = ceiling P ↔ P = reversal P := by
  rw [symmetric_iff_bias]
  constructor
  · intro h
    filter_upwards [(equality_iff P).mp h] with x hx
    rw [hx.1]
    exact abs_eq_zero.mp (hx.2.trans hs)
  · intro h
    have hz : score P = 0 := by nlinarith [radius_sq P]
    rw [chi_eq, ceiling, hz]
    have ho : overlap P =ᵐ[symmMeasure P] fun _ => 1 := by
      filter_upwards [h] with x hx
      simp [overlap, hx]
    rw [integral_congr_ae ho]
    simp

theorem boundary (hs : radius P = 1) : chi P = 0 ∧ ceiling P = 0 := by
  have hz : ceiling P = 0 := by nlinarith [ceiling_sq P, radius_sq P]
  exact ⟨le_antisymm ((upper P).trans hz.le) (chi_nonneg P), hz⟩

lemma parallel (v : Space d) (x : Sphere d) (hx : proj v x = ‖v‖) :
    v = ‖v‖ • x.val := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, unit_norm, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  unfold proj at hx
  rw [hx]
  ring

/-- In the degenerate case each section is a singleton. -/
theorem degenerate (hs : radius P = ‖q P‖) (hp : 0 < radius P) :
    ∃ u : Sphere d, (∀ x, proj (q P) x = radius P ↔ x = u) ∧
      (∀ x, proj (q P) x = -radius P ↔ x = antipode u) := by
  have hn : 0 < ‖q P‖ := hs ▸ hp
  let u : Sphere d := ⟨‖q P‖⁻¹ • q P, by
    simp [norm_smul, hn.ne']⟩
  have hu : ∀ x, proj (q P) x = radius P ↔ x = u := by
    intro x
    rw [hs]
    constructor
    · intro hx
      apply Subtype.ext
      change x.val = ‖q P‖⁻¹ • q P
      conv_rhs => arg 2; rw [parallel _ _ hx]
      rw [inv_smul_smul₀ hn.ne']
    · rintro rfl
      change ⟪q P, ‖q P‖⁻¹ • q P⟫ = _
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hn.ne', one_mul]
  refine ⟨u, hu, ?_⟩
  intro x
  constructor
  · intro hx
    have ht := (hu (antipode x)).mp (by simp [hx])
    rw [← ht, antipode_twice]
  · rintro rfl
    rw [proj_neg, (hu u).mpr rfl]


lemma drift_slack :
    ∫ x, ‖mean P - proj (q P) x • x.val‖ ^ 2 ∂P = score P - ‖mean P‖ ^ 2 := by
  have he : ∀ x : Sphere d, ‖mean P - proj (q P) x • x.val‖ ^ 2 =
      ‖mean P‖ ^ 2 - 2 * (proj (q P) x * proj (mean P) x) + proj (q P) x ^ 2 := by
    intro x
    rw [norm_sub_sq_real, norm_smul, unit_norm, mul_one, Real.norm_eq_abs,
      sq_abs, real_inner_smul_right]
    rfl
  simp only [he]
  have hint := (intCont P ((continuous_proj (q P)).mul (continuous_proj (mean P)))).const_mul 2
  rw [integral_add ((integrable_const _).sub' hint) (intCont P ((continuous_proj (q P)).pow 2)),
    integral_sub (integrable_const _) hint, integral_const_mul, second, moment_q,
    real_inner_self_eq_norm_sq, score_eq, integral_const]
  simp
  ring

lemma drift_le : ‖mean P‖ ^ 2 ≤ score P := by
  apply sub_nonneg.mp
  rw [← drift_slack]
  exact integral_nonneg (fun _ => sq_nonneg _)

def rank := Module.finrank ℝ (LinearMap.range (moment P))

/-- Corollary 4.3. Refinement of the drift-only envelope. -/
theorem driftEnvelope :
    chi P ≤ ceiling P ∧ ceiling P ≤ Real.sqrt (1 - ‖mean P‖ ^ 2) ∧
    (mean P ≠ 0 → ceiling P = Real.sqrt (1 - ‖mean P‖ ^ 2) → rank P = 1) := by
  refine ⟨upper P, Real.sqrt_le_sqrt (sub_le_sub_left (drift_le P) _), ?_⟩
  intro hn he
  have ht := ceiling_sq P
  rw [he, Real.sq_sqrt (sub_nonneg.mpr ((drift_le P).trans (score_le P)))] at ht
  have hz := drift_slack P
  rw [show score P - ‖mean P‖ ^ 2 = 0 by linarith] at hz
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (intCont P (f := fun x => ‖mean P - proj (q P) x • x.val‖ ^ 2) (by fun_prop))).mp hz
  have hr : LinearMap.range (moment P) = Submodule.span ℝ {mean P} := by
    apply le_antisymm _ (Submodule.span_le.mpr (singleton_subset_iff.mpr (mean_mem P)))
    rintro _ ⟨v, rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨∫ x, proj v x * (proj (q P) x)⁻¹ ∂P, ?_⟩
    rw [← integral_smul_const]
    change _ = ∫ x, proj v x • x.val ∂P
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    have h : mean P = proj (q P) x • x.val :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
    have hne : proj (q P) x ≠ 0 := fun he' => hn (by simpa [he'] using h)
    rw [h, mul_smul, inv_smul_smul₀ hne]
  rw [rank, hr, finrank_span_singleton hn]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

abbrev Op (d : ℕ) := Module.End ℝ (Space d)

/-- Trace specified by the diagonal sum in orthonormal coordinates. -/
def TraceOne (M : Op d) : Prop :=
  ∀ B : OrthonormalBasis (Fin d) ℝ (Space d), ∑ i, ⟪B i, M (B i)⟫ = 1

def PSD (M : Op d) : Prop := M.IsSymmetric ∧ ∀ v, 0 ≤ ⟪v, M v⟫

/-- Quadratic form of the augmented matrix on ℝ ⊕ ℝᵈ. -/
def BlockPSD (b : Space d) (M : Op d) : Prop :=
  M.IsSymmetric ∧ ∀ a : ℝ, ∀ v, 0 ≤ a ^ 2 + 2 * a * ⟪v, b⟫ + ⟪v, M v⟫

def Atomic (P : Measure (Sphere d)) : Prop :=
  ∃ A : Set (Sphere d), A.Finite ∧ ∀ᵐ x ∂P, x ∈ A

def Represents (P : Measure (Sphere d)) (b : Space d) (M : Op d) : Prop :=
  ∃ _ : IsProbabilityMeasure P, mean P = b ∧ moment P = M

lemma represents_iff {P : Measure (Sphere d)} [IsProbabilityMeasure P]
    {b : Space d} {M : Op d} :
    Represents P b M ↔
    (∀ v, (∫ x, proj v x ∂P) = ⟪v, b⟫) ∧
    (∀ v w, (∫ x, proj v x * proj w x ∂P) = ⟪w, M v⟫) := by
  simp only [first, second]
  constructor
  · rintro ⟨_, rfl, rfl⟩
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨h, g⟩
    exact ⟨inferInstance, ext_inner_left ℝ h,
      LinearMap.ext (fun v => ext_inner_left ℝ (g v))⟩

lemma trace_one (P : Measure (Sphere d)) [IsProbabilityMeasure P] : TraceOne (moment P) := by
  intro B
  simp_rw [← secondSq]
  rw [← integral_finset_sum _ (fun i _ => intCont P ((continuous_proj (B i)).pow 2))]
  have h (x : Sphere d) : ∑ i, proj (B i) x ^ 2 = 1 := by
    simpa [proj, Real.norm_eq_abs] using B.sum_sq_norm_inner_right x.val
  simp [h]

lemma block_of_pinv {b : Space d} {M : Op d} (h : PSD M)
    (hr : b ∈ LinearMap.range M) (hs : ⟪pinv M b, b⟫ ≤ 1) : BlockPSD b M := by
  refine ⟨h.1, fun a v => ?_⟩
  have hq : M (pinv M b) = b := (pinv_spec _ _).1.trans (Submodule.starProjection_eq_self_iff.mpr hr)
  have hc : ⟪pinv M b, M v⟫ = ⟪v, b⟫ := by rw [← h.1, hq, real_inner_comm]
  have hh := h.2 (v + a • pinv M b)
  simp only [map_add, map_smul, hq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hc] at hh
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hs)]

lemma moment_psd (P : Measure (Sphere d)) [IsProbabilityMeasure P] : PSD (moment P) :=
  ⟨symmetric P, fun v => by rw [← secondSq]; exact integral_nonneg fun x => sq_nonneg _⟩

def blend (a : ℝ) (P Q : Measure (Sphere d)) :=
  ENNReal.ofReal a • P + ENNReal.ofReal (1 - a) • Q

lemma blend_prob {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (P Q : Measure (Sphere d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (blend a P Q) := by
  constructor
  simp only [blend, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add ha (sub_nonneg.mpr ha')]
  simp

lemma blend_int {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (P Q : Measure (Sphere d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Sphere d → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂blend a P Q = a * (∫ x, f x ∂P) + (1 - a) * ∫ x, f x ∂Q := by
  rw [blend, integral_add_measure ((intCont P hf).smul_measure ENNReal.ofReal_ne_top)
    ((intCont Q hf).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha')]

lemma blend_atomic (a : ℝ) {P Q : Measure (Sphere d)} (hp : Atomic P) (hq : Atomic Q) :
    Atomic (blend a P Q) := by
  obtain ⟨A, hA, h⟩ := hp
  obtain ⟨B, hB, g⟩ := hq
  refine ⟨A ∪ B, hA.union hB, ae_add_measure_iff.mpr ⟨?_, ?_⟩⟩
  · exact Measure.smul_absolutelyContinuous.ae_le (h.mono fun _ hx => Or.inl hx)
  · exact Measure.smul_absolutelyContinuous.ae_le (g.mono fun _ hx => Or.inr hx)

lemma dirac_atomic (x : Sphere d) : Atomic (Measure.dirac x) :=
  ⟨{x}, finite_singleton _, (ae_dirac_iff (measurableSet_singleton x)).mpr rfl⟩

/-- The two ends of a chord carry a distribution of mean b with
variance 1 − ‖b‖² along the chord. -/
lemma chord (b e : Space d) (he : ‖e‖ = 1) (hb : 0 < 1 - ‖b‖ ^ 2) :
    ∃ P : Measure (Sphere d), IsProbabilityMeasure P ∧ Atomic P ∧
    (∀ v, (∫ x, proj v x ∂P) = ⟪v, b⟫) ∧
    (∀ v w, (∫ x, proj v x * proj w x ∂P) =
      ⟪v, b⟫ * ⟪w, b⟫ + (1 - ‖b‖ ^ 2) * (⟪v, e⟫ * ⟪w, e⟫)) := by
  let t := Real.sqrt (⟪b,e⟫ ^ 2 + (1 - ‖b‖ ^ 2))
  have ht : t ^ 2 = ⟪b,e⟫ ^ 2 + (1 - ‖b‖ ^ 2) := Real.sq_sqrt (by positivity)
  have ht' : 0 ≤ t := Real.sqrt_nonneg _
  let u := t - ⟪b,e⟫
  let l := -t - ⟪b,e⟫
  have hu : 0 < u := by unfold u; nlinarith
  have hl : l < 0 := by unfold l; nlinarith
  have H (r : ℝ) (hr : (r + ⟪b,e⟫) ^ 2 = t ^ 2) :
      b + r • e ∈ Metric.sphere (0 : Space d) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    nlinarith
  let x : Sphere d := ⟨_, H u (by simp [u])⟩
  let y : Sphere d := ⟨_, H l (by simp [l])⟩
  let a := -l / (u - l)
  have hpos : 0 < u - l := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hpos.le
  have hle : a ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have hm : a * u + (1-a) * l = 0 := by
    have : a * (u-l) = -l := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hv : a * u ^ 2 + (1-a) * l ^ 2 = 1 - ‖b‖ ^ 2 := by
    have hp : u*l = -(1 - ‖b‖ ^ 2) := by unfold u l; nlinarith
    nlinarith [congrArg (fun z => z * (u+l)) hm]
  refine ⟨_, blend_prob ha hle (Measure.dirac x) (Measure.dirac y),
    blend_atomic a (dirac_atomic x) (dirac_atomic y), ?_, ?_⟩
  · intro v
    rw [blend_int ha hle _ _ (continuous_proj _), integral_dirac, integral_dirac]
    simp only [proj, x, y, inner_add_right, real_inner_smul_right]
    nlinarith [congrArg (fun z => z * ⟪v,e⟫) hm]
  · intro v w
    rw [blend_int ha hle _ _ ((continuous_proj _).mul (continuous_proj _)), integral_dirac,
      integral_dirac]
    simp only [proj, x, y, inner_add_right, real_inner_smul_right]
    linear_combination
      (⟪v,b⟫ * ⟪w,e⟫ + ⟪w,b⟫ * ⟪v,e⟫) * hm + (⟪v,e⟫ * ⟪w,e⟫) * hv


lemma mix_atoms {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (P : ι → Measure (Sphere d))
    (hp : ∀ i, IsProbabilityMeasure (P i)) (hf : ∀ i, Atomic (P i)) :
    ∃ Q : Measure (Sphere d), IsProbabilityMeasure Q ∧ Atomic Q ∧
      ∀ f : Sphere d → ℝ, Continuous f →
        (∫ x, f x ∂Q) = ∑ i, a i * ∫ x, f x ∂P i := by
  let Q := ∑ i, ENNReal.ofReal (a i) • P i
  refine ⟨Q, ?_, ?_, ?_⟩
  · constructor
    simp only [Q, Measure.finset_sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), hs, ENNReal.ofReal_one]
  · unfold Atomic at hf
    choose A hA h using hf
    refine ⟨⋃ i, A i, finite_iUnion hA, ?_⟩
    rw [ae_iff, Measure.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hh := (h i).mono (fun x hx => mem_iUnion.mpr (⟨i, hx⟩ : ∃ j, x ∈ A j))
    rw [Measure.smul_apply, ae_iff.mp hh, smul_zero]
  · intro f hc
    unfold Q
    rw [integral_finset_sum_measure (fun i _ => (intCont (P i) hc).smul_measure
      ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (ha i), smul_eq_mul]

def outer (b : Space d) : Op d := ((innerₗ (Space d)) b).smulRight b

lemma outer_eval (b v w : Space d) : ⟪w, outer b v⟫ = ⟪v,b⟫ * ⟪w,b⟫ := by
  rw [outer, LinearMap.smulRight_apply, innerₗ_apply, real_inner_smul_right, real_inner_comm v]

lemma cov_decomp (b : Space d) (M : Op d) (ht : TraceOne M) (hy : BlockPSD b M) :
    ∃ (B : OrthonormalBasis (Fin d) ℝ (Space d)) (t : Fin d → ℝ),
      (∀ i, 0 ≤ t i) ∧ (∑ i, t i = 1 - ‖b‖ ^ 2) ∧
      ∀ v w, ⟪w, M v⟫ = ⟪v,b⟫ * ⟪w,b⟫ + ∑ i, t i * (⟪v,B i⟫ * ⟪w,B i⟫) := by
  let C := M - outer b
  have hc (v w) : ⟪w, C v⟫ = ⟪w, M v⟫ - ⟪v,b⟫ * ⟪w,b⟫ := by
    rw [show C v = M v - outer b v from rfl, inner_sub_right, outer_eval]
  have hsym : C.IsSymmetric := by
    intro v w
    rw [real_inner_comm, hc, hc, ← hy.1, real_inner_comm (M w), mul_comm]
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  let B := hsym.eigenvectorBasis hd
  let t := hsym.eigenvalues hd
  have he (i) : C (B i) = t i • B i := by
    simp [B, t, hsym.apply_eigenvectorBasis]
  have hv (i) : t i = ⟪B i, M (B i)⟫ - ⟪B i,b⟫ ^ 2 := by
    have h := hc (B i) (B i)
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, B.norm_eq_one] at h
    nlinarith
  refine ⟨B, t, ?_, ?_, ?_⟩
  · intro i
    rw [hv]
    nlinarith [hy.2 (-⟪B i,b⟫) (B i)]
  · simp_rw [hv]
    rw [Finset.sum_sub_distrib, ht B]
    congr 1
    simpa [Real.norm_eq_abs] using B.sum_sq_norm_inner_right b
  · intro v w
    have h := B.sum_inner_mul_inner w (C v)
    have ha (i) : ⟪w,B i⟫ * ⟪B i,C v⟫ = t i * (⟪v,B i⟫ * ⟪w,B i⟫) := by
      rw [← hsym, he, real_inner_smul_left, real_inner_comm v]
      ring
    simp_rw [ha, hc] at h
    linarith

lemma atomic_of_block (b : Space d) (M : Op d) (ht : TraceOne M) (hy : BlockPSD b M) :
    ∃ P, Represents P b M ∧ Atomic P := by
  obtain ⟨B, t, hp, hs, hv⟩ := cov_decomp b M ht hy
  have hn : 0 ≤ 1 - ‖b‖ ^ 2 := hs ▸ Finset.sum_nonneg (fun i _ => hp i)
  rcases hn.eq_or_lt with hz | hpos
  · have hb : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp (hs.trans hz.symm)
    let x : Sphere d := ⟨b, by simp [hb]⟩
    refine ⟨Measure.dirac x, represents_iff.mpr ⟨?_, ?_⟩, dirac_atomic _⟩
    · intro v
      rw [integral_dirac]; rfl
    · intro v w
      rw [integral_dirac, hv]
      simp [hzero, proj, x]
  · let a := fun i => t i / (1 - ‖b‖ ^ 2)
    have ha (i) : 0 ≤ a i := div_nonneg (hp i) hpos.le
    have has : ∑ i, a i = 1 := by rw [show ∑ i, a i = (∑ i, t i) / (1 - ‖b‖ ^ 2)
        from (Finset.sum_div _ _ _).symm, hs, div_self hpos.ne']
    choose P hP hF h1 h2 using fun i => chord b (B i) (B.norm_eq_one i) hpos
    obtain ⟨Q, hq, hf, hmix⟩ := mix_atoms a ha has P hP hF
    refine ⟨Q, represents_iff.mpr ⟨?_, ?_⟩, hf⟩
    · intro v
      rw [hmix _ (continuous_proj v)]
      simp_rw [h1]
      rw [← Finset.sum_mul, has, one_mul]
    · intro v w
      rw [hmix _ ((continuous_proj v).mul (continuous_proj w)), hv]
      simp_rw [h2, mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, has, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, show a i * (1 - ‖b‖ ^ 2) =
        t i from div_mul_cancel₀ _ hpos.ne']

/-- Lemma 2.1. Both criteria and finite atomic realization. -/
theorem feasible (b : Space d) (M : Op d) :
    ((∃ P, Represents P b M) ↔ PSD M ∧ TraceOne M ∧
        b ∈ LinearMap.range M ∧ ⟪pinv M b,b⟫ ≤ 1) ∧
    ((∃ P, Represents P b M) ↔ PSD M ∧ TraceOne M ∧ BlockPSD b M) ∧
    ((∃ P, Represents P b M) → ∃ Q, Represents Q b M ∧ Atomic Q) := by
  have h1 : (∃ P, Represents P b M) → PSD M ∧ TraceOne M ∧
      b ∈ LinearMap.range M ∧ ⟪pinv M b,b⟫ ≤ 1 := by
    rintro ⟨P, hP, rfl, rfl⟩
    exact ⟨moment_psd P, trace_one P, mean_mem P, score_le P⟩
  have h2 : (∃ P, Represents P b M) → PSD M ∧ TraceOne M ∧ BlockPSD b M := by
    intro he
    obtain ⟨h,t,r,s⟩ := h1 he
    exact ⟨h,t,block_of_pinv h r s⟩
  have h3 : TraceOne M → BlockPSD b M → ∃ P, Represents P b M :=
    fun t h => (atomic_of_block b M t h).imp fun _ hp => hp.1
  exact ⟨⟨h1, fun ⟨h,t,r,s⟩ => h3 t (block_of_pinv h r s)⟩,
    ⟨h2, fun ⟨_,t,h⟩ => h3 t h⟩,
    fun he => atomic_of_block b M (h2 he).2.1 (h2 he).2.2⟩

end AntipodalAffinity
end
