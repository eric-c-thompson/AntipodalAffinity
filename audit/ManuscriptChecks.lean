import AntipodalAffinity.Weak

/- Supplement to AntipodalAffinity. Run from the project root using
   lake env lean <path-to-this-file>
   after lake build. No changes to the original modules are required. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

/-- Theorem 4.1, with the numerical feasibility criterion as input.
    Both ranks include a finite realization of every endpoint. -/
theorem rangeForPair (b : Space d) (M : Op d)
    (hf : PSD M ∧ TraceOne M ∧ b ∈ LinearMap.range M ∧ ⟪pinv M b,b⟫ ≤ 1) :
    let r := Module.finrank ℝ (LinearMap.range M)
    let c := Real.sqrt (1 - ⟪pinv M b,b⟫)
    1 ≤ r ∧
    (r = 1 → chi '' Fiber b M = {c}) ∧
    (2 ≤ r → chi '' Fiber b M = Icc 0 c ∧
      ∃ Q ∈ Fiber b M, Atomic Q ∧ chi Q = 0) ∧
    (∃ Q ∈ Fiber b M, Atomic Q ∧ chi Q = c) := by
  obtain ⟨P,hP,rfl,rfl⟩ := (feasible b M).1.mpr hf
  obtain ⟨u,hu⟩ := (range_support P).exists
  have hn : u.val ≠ 0 := by intro h; simpa [h] using unit_norm u
  have hpos : 1 ≤ rank P := by
    rw [rank, ← show Module.finrank ℝ (Submodule.span ℝ {u.val}) = 1 from finrank_span_singleton hn]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (singleton_subset_iff.mpr hu))
  exact ⟨hpos, fun h => ((momentRange P).1 h).1,
    fun h => ⟨((momentRange P).2 h).1, ((momentRange P).2 h).2.1⟩, upper_atom P⟩

/-- Proposition 5.3 with the pair as input and the maximizing set made explicit. -/
theorem stabilityForPair (b : Space d) (M : Op d)
    (hf : PSD M ∧ TraceOne M ∧ b ∈ LinearMap.range M ∧ ⟪pinv M b,b⟫ ≤ 1) :
    let c := Real.sqrt (1 - ⟪pinv M b,b⟫)
    let F := {P : Laws d | Represents (law P) b M}
    let A := {P ∈ F | chi (law P) = c}
    (∀ R : ℕ → Laws d, (∀ j, R j ∈ F) →
      Tendsto (fun j => chi (law (R j))) atTop (𝓝 c) →
      ∀ P, MapClusterPt P atTop R → P ∈ A) ∧
    IsCompact A ∧
    ∀ U ∈ 𝓝ˢ A, ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ F, c - chi (law P) < δ → P ∈ U := by
  obtain ⟨P,hP,rfl,rfl⟩ := (feasible b M).1.mpr hf
  exact weakStability ⟨P,hP⟩

/-- In the degenerate case s = ‖q‖ = 1 the original law is concentrated
    at a single point. This does not assert the same conclusion from s = 1 alone. -/
theorem degenerateEndpoint (P : Measure (Sphere d)) [IsProbabilityMeasure P]
    (hs : radius P = ‖q P‖) (h1 : radius P = 1) :
    ∃ u : Sphere d, ∀ᵐ x ∂P, x = u := by
  obtain ⟨u,hu,_⟩ := degenerate P hs (by rw [h1]; norm_num)
  have hn (x : Sphere d) : 0 ≤ 1 - proj (q P) x := by
    apply sub_nonneg.mpr
    simpa [proj, ← hs, h1] using real_inner_le_norm (q P) x.val
  have hi := (integrable_const (μ := P) (1 : ℝ)).sub (intCont P (continuous_proj (q P)))
  have he : (∫ x, 1 - proj (q P) x ∂P) = 0 := by
    rw [integral_sub (integrable_const _) (intCont P (continuous_proj _)),
      integral_const, measureReal_univ_eq_one, one_smul, first, ← score, ← radius_sq, h1]
    norm_num
  refine ⟨u, ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp he] with x hx
  apply (hu x).mp
  rw [h1]
  exact (sub_eq_zero.mp hx).symm

/-- Equation (1) for arbitrary probability measures, extending the argument
    of chi_ref in Invisibility.lean beyond an antipodal pair. -/
theorem affinityReference {α : Type} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : Measure α} [SigmaFinite T] (hp : P ≪ T) (hq : Q ≪ T) :
    affinity P Q = ∫ x, Real.sqrt (density P T x * density Q T x) ∂T := by
  let S := (2 : ℝ≥0∞)⁻¹ • (P + Q)
  haveI : IsProbabilityMeasure S := by
    constructor
    simp only [S, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
      measure_univ, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hp' : P ≪ S :=
    (Measure.absolutelyContinuous_of_le (show P ≤ P + Q from
      fun s => by rw [Measure.add_apply]; exact le_self_add)).trans
      (Measure.absolutelyContinuous_smul (by norm_num))
  have hq' : Q ≪ S :=
    (Measure.absolutelyContinuous_of_le (show Q ≤ P + Q from
      fun s => by rw [Measure.add_apply]; exact le_add_self)).trans
      (Measure.absolutelyContinuous_smul (by norm_num))
  have hs : S ≪ T := (hp.add_left hq).smul_left _
  change (∫ x, Real.sqrt (density P S x * density Q S x) ∂S) = _
  rw [← integral_rnDeriv_smul hs]
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := T) hp',
    Measure.rnDeriv_mul_rnDeriv (κ := T) hq'] with x hx hy
  simp only [Pi.mul_apply] at hx hy
  simp only [density,← hx,← hy,ENNReal.toReal_mul,smul_eq_mul]
  rw [mul_mul_mul_comm, ← sq, mul_comm (_ * _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ENNReal.toReal_nonneg]

#print axioms affinityReference
#print axioms rangeForPair
#print axioms stabilityForPair
#print axioms degenerateEndpoint
end AntipodalAffinity
end
