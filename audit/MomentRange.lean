import AntipodalAffinity.Deficit

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma reverse_twice : reversal (reversal P) = P := by
  rw [reversal, reversal, Measure.map_map continuous_antipode.measurable
    continuous_antipode.measurable, show antipode ∘ antipode = (id : Sphere d → Sphere d)
      from funext antipode_twice, Measure.map_id]

omit [IsProbabilityMeasure P] in
lemma reverse_single (x : Sphere d) :
    (reversal P).real {x} = P.real {antipode x} := by
  have h : antipode ⁻¹' {x} = {antipode x} := by
    ext y
    change antipode y = x ↔ y = antipode x
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  rw [measureReal_def, reversal, Measure.map_apply continuous_antipode.measurable
    (measurableSet_singleton _), h]; rfl

omit [IsProbabilityMeasure P] in
lemma reverse_ae {A : Set (Sphere d)} (hf : A.Finite) (ha : ∀ᵐ x ∂P, x ∈ A) :
    ∀ᵐ x ∂reversal P, x ∈ antipode '' A := by
  apply (ae_map_iff continuous_antipode.measurable.aemeasurable
    (hf.image antipode).measurableSet).mpr
  exact ha.mono fun x hx => mem_image_of_mem _ hx

omit [IsProbabilityMeasure P] in
lemma reverse_atomic (h : Atomic P) : Atomic (reversal P) := by
  obtain ⟨A,hf,ha⟩ := h
  exact ⟨_, hf.image antipode, reverse_ae P hf ha⟩

omit [IsProbabilityMeasure P] in
lemma finite_carrier (h : Atomic P) :
    ∃ A : Finset (Sphere d), (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ x ∂reversal P, x ∈ A) := by
  obtain ⟨A,hf,ha⟩ := h
  have h' := hf.union (hf.image antipode)
  refine ⟨h'.toFinset, ?_, ?_⟩
  · exact ha.mono fun _ hx => h'.mem_toFinset.mpr (Or.inl hx)
  · exact (reverse_ae P hf ha).mono fun _ hx => h'.mem_toFinset.mpr (Or.inr hx)

omit [IsProbabilityMeasure P] in
lemma finite_integral {f : Sphere d → ℝ} (hi : Integrable f P)
    {A : Finset (Sphere d)} (ha : ∀ᵐ x ∂P, x ∈ A) :
    (∫ x, f x ∂P) = ∑ x ∈ A, P.real {x} * f x := by
  have h := integral_finset A f hi.integrableOn
  rw [show P.restrict (A : Set _) = P from Measure.restrict_eq_self_of_ae_mem ha] at h
  exact h

lemma finite_mass {A : Finset (Sphere d)} (ha : ∀ᵐ x ∂P, x ∈ A) :
    ∑ x ∈ A, P.real {x} = 1 := by
  simpa using (finite_integral P (integrable_const (1 : ℝ)) ha).symm

lemma density_atom (Q : Measure (Sphere d)) [IsProbabilityMeasure Q]
    (h : Q ≪ P) (x : Sphere d) : P.real {x} * density Q P x = Q.real {x} := by
  have he := setIntegral_rnDeriv_smul (f := fun _ => (1 : ℝ)) h (measurableSet_singleton x)
  simpa only [integral_singleton, smul_eq_mul, mul_one] using he

lemma finite_chi {A : Finset (Sphere d)} (ha : ∀ᵐ x ∂P, x ∈ A)
    (hb : ∀ᵐ x ∂reversal P, x ∈ A) :
    chi P = ∑ x ∈ A, Real.sqrt (P.real {x} * P.real {antipode x}) := by
  have hs : ∀ᵐ x ∂symmMeasure P, x ∈ A :=
    Measure.smul_absolutelyContinuous.ae_le (ae_add_measure_iff.mpr ⟨ha,hb⟩)
  let f := fun x => Real.sqrt (density P (symmMeasure P) x *
    density (reversal P) (symmMeasure P) x)
  have he : f =ᵐ[symmMeasure P] overlap P := by
    filter_upwards [density_sum P] with x hx
    unfold f overlap bias
    rw [show density (reversal P) (symmMeasure P) x = 2 - density P (symmMeasure P) x by linarith]
    ring_nf
  change (∫ x, f x ∂symmMeasure P) = _
  rw [finite_integral _ ((intOverlap P).congr he.symm) hs]
  apply Finset.sum_congr rfl
  intro x _
  rw [← reverse_single, ← density_atom _ P (ac_symm P), ← density_atom _ _ (reversal_ac P)]
  unfold f
  rw [mul_mul_mul_comm ((symmMeasure P).real {x}), ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq measureReal_nonneg]

lemma blend_mass (Q : Measure (Sphere d)) [IsProbabilityMeasure Q] {a : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) (x : Sphere d) :
    (blend a P Q).real {x} = a * P.real {x} + (1-a) * Q.real {x} := by
  have hn (u : ℝ) (R : Measure (Sphere d)) [IsProbabilityMeasure R] :
      (ENNReal.ofReal u • R) {x} ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [blend, measureReal_add_apply (hn _ P) (hn _ Q)]
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (sub_nonneg.mpr hb)]

omit [IsProbabilityMeasure P] in
lemma reverse_blend (Q : Measure (Sphere d)) (a : ℝ) :
    reversal (blend a P Q) = blend a (reversal P) (reversal Q) := by
  rw [reversal, blend, Measure.map_add _ _ continuous_antipode.measurable,
    Measure.map_smul, Measure.map_smul]
  rfl

lemma chi_flip (h : Atomic P) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    2 * Real.sqrt (a * (1-a)) ≤ chi (blend a P (reversal P)) := by
  haveI := blend_prob ha hb P (reversal P)
  obtain ⟨A, hA, hR⟩ := finite_carrier P h
  have hs : ∀ᵐ x ∂blend a P (reversal P), x ∈ A := ae_add_measure_iff.mpr
    ⟨Measure.smul_absolutelyContinuous.ae_le hA, Measure.smul_absolutelyContinuous.ae_le hR⟩
  have hr : ∀ᵐ x ∂reversal (blend a P (reversal P)), x ∈ A := by
    rw [reverse_blend, reverse_twice]
    exact ae_add_measure_iff.mpr
      ⟨Measure.smul_absolutelyContinuous.ae_le hR, Measure.smul_absolutelyContinuous.ae_le hA⟩
  rw [finite_chi _ hs hr]
  calc
    _ = ∑ x ∈ A, Real.sqrt (a * (1-a)) * (P.real {x} + (reversal P).real {x}) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, finite_mass _ hA, finite_mass _ hR]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      rw [blend_mass _ _ ha hb, blend_mass _ _ ha hb, reverse_single, reverse_single, antipode_twice]
      have key (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
          Real.sqrt (a*(1-a)) * (u+v) ≤
            Real.sqrt ((a*u+(1-a)*v) * (a*v+(1-a)*u)) := by
        have hc : 0 ≤ (a*u+(1-a)*v) * (a*v+(1-a)*u) :=
          mul_nonneg (by have := sub_nonneg.mpr hb; positivity)
            (by have := sub_nonneg.mpr hb; positivity)
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, Real.sq_sqrt (mul_nonneg ha (sub_nonneg.mpr hb)), Real.sq_sqrt hc]
        nlinarith only [mul_nonneg (sq_nonneg (2*a-1)) (mul_nonneg hu hv)]
      exact key _ _ measureReal_nonneg measureReal_nonneg


lemma score_scale (a : ℝ) :
    ⟪pinv (moment P) (a • mean P), a • mean P⟫ = a ^ 2 * score P := by
  have hz := (pinv_spec (moment P) (a • mean P)).1.trans
    (Submodule.starProjection_eq_self_iff.mpr ((LinearMap.range _).smul_mem a (mean_mem P)))
  rw [real_inner_smul_right]
  have he : ⟪pinv (moment P) (a • mean P), mean P⟫ = a * score P := by
    calc
      _ = ⟪pinv (moment P) (a • mean P), moment P (q P)⟫ := by rw [moment_q]
      _ = _ := by rw [← symmetric P, hz, real_inner_smul_left, real_inner_comm]; rfl
  rw [he]; ring

def Fiber (b : Space d) (M : Op d) := {Q | Represents Q b M}

lemma same_ceiling {Q : Measure (Sphere d)} [IsProbabilityMeasure Q]
    (h : Represents Q (mean P) (moment P)) : ceiling Q = ceiling P := by
  obtain ⟨_,hb,hm⟩ := h
  simp only [ceiling, score, q, hb, hm]

/-- Theorem 4.1. The upper endpoint has a finite representative in any rank. -/
theorem upper_atom :
    ∃ Q, Represents Q (mean P) (moment P) ∧ Atomic Q ∧ chi Q = ceiling P := by
  let s := radius P
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = score P := radius_sq P
  have hs1 : s ≤ 1 := by nlinarith [score_le P]
  have hc : s • (s⁻¹ • mean P) = mean P := by
    by_cases hz : s = 0
    · have hm : mean P = 0 := norm_eq_zero.mp (by nlinarith [drift_le P])
      simp [hm]
    · exact smul_inv_smul₀ hz _
  have hv : ⟪pinv (moment P) (s⁻¹ • mean P), s⁻¹ • mean P⟫ ≤ 1 := by
    rw [score_scale, ← hs2, ← mul_pow]
    by_cases hz : s = 0
    · simp [hz]
    · simp [hz]
  obtain ⟨X, ⟨hX, hx, hm⟩, hf⟩ := atomic_of_block _ _ (trace_one P)
    (block_of_pinv (moment_psd P) ((LinearMap.range _).smul_mem _ (mean_mem P)) hv)
  let a := (1+s)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : a ≤ 1 := by unfold a; linarith
  let Q := blend a X (reversal X)
  haveI hQ : IsProbabilityMeasure Q := blend_prob ha hb X _
  have hr : Represents Q (mean P) (moment P) := by
    apply represents_iff.mpr
    constructor
    · intro v
      unfold Q
      rw [blend_int ha hb _ _ (continuous_proj v),
        intReverse _ (continuous_proj v)]
      simp only [proj_neg, integral_neg, first]
      have h : s * ⟪v, mean X⟫ = ⟪v, mean P⟫ := by rw [← real_inner_smul_right, hx, hc]
      unfold a
      nlinarith
    · intro v w
      unfold Q
      rw [blend_int ha hb _ _ ((continuous_proj v).mul (continuous_proj w)),
        intReverse _ ((continuous_proj v).mul (continuous_proj w))]
      simp only [proj_neg, neg_mul_neg, second, hm]
      ring
  refine ⟨Q, hr, blend_atomic _ hf (reverse_atomic _ hf), le_antisymm
    ((upper Q).trans_eq (same_ceiling P hr)) (le_trans ?_ (chi_flip X hf ha hb))⟩
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  unfold a
  nlinarith

lemma range_support :
    ∀ᵐ x ∂P, x.val ∈ LinearMap.range (moment P) := by
  let K := LinearMap.ker (moment P)
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  have h (i : Fin d) : ∀ᵐ x ∂P, proj (K.starProjection (B i)) x = 0 := by
    let v := K.starProjection (B i)
    have he : ∫ x, proj v x ^ 2 ∂P = 0 := by
      rw [secondSq, LinearMap.mem_ker.mp (K.starProjection_apply_mem _), inner_zero_right]
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (proj v x))
      (intCont P ((continuous_proj v).pow 2))).mp he
    filter_upwards [hz] with x hx using sq_eq_zero_iff.mp hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [← (LinearMap.range (moment P)).orthogonal_orthogonal, (symmetric P).orthogonal_range]
  intro v hv
  have he : ⟪K.starProjection v, x.val⟫ = 0 := by
    rw [← B.sum_repr v, map_sum, sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, real_inner_smul_left, show ⟪K.starProjection (B i), x.val⟫ = 0 from hx i, mul_zero]
  rwa [Submodule.starProjection_eq_self_iff.mpr (show v ∈ K from hv)] at he

lemma line_support (u : Sphere d) (hu : u.val ∈ LinearMap.range (moment P))
    (hr : rank P = 1) : ∀ᵐ x ∂P, x = u ∨ x = antipode u := by
  have hn : u.val ≠ 0 := by intro h; simpa [h] using unit_norm u
  have he : Submodule.span ℝ {u.val} = LinearMap.range (moment P) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hu))
      ((finrank_span_singleton hn).trans hr.symm)
  filter_upwards [range_support P] with x hx
  rw [← he, Submodule.mem_span_singleton] at hx
  obtain ⟨r, hr'⟩ := hx
  have h : |r| = 1 := by simpa [norm_smul] using congrArg norm hr'
  rcases (abs_eq zero_le_one).mp h with rfl | rfl
  · left; exact Subtype.ext (by simpa using hr'.symm)
  · right; exact Subtype.ext (by simpa using hr'.symm)

lemma line_unique (hr : rank P = 1) {Q : Measure (Sphere d)}
    (h : Represents Q (mean P) (moment P)) : P = Q := by
  obtain ⟨hQ, hb, hm⟩ := h
  obtain ⟨u, hu⟩ := (range_support P).exists
  have hu' : u.val ∈ LinearMap.range (moment Q) := by rwa [hm]
  have hr' : rank Q = 1 := by rw [rank, hm]; exact hr
  apply Measure.ext
  intro A hA
  let f := A.indicator (fun _ => (1:ℝ))
  let a := (f u + f (antipode u)) / 2
  let b := (f u - f (antipode u)) / 2
  have hi (R : Measure (Sphere d)) [IsProbabilityMeasure R]
      (hs : ∀ᵐ x ∂R, x = u ∨ x = antipode u) :
      R.real A = a + b * ⟪u.val, mean R⟫ := by
    have hh : f =ᵐ[R] fun x => a + b * proj u.val x := by
      have hp : proj u.val u = 1 := by simp [proj, real_inner_self_eq_norm_sq]
      filter_upwards [hs] with x hx
      rcases hx with rfl | rfl <;> simp only [proj_neg, hp, a, b] <;> ring
    have he := integral_congr_ae hh
    rw [integral_add (integrable_const _) ((intCont R (continuous_proj _)).const_mul _),
      integral_const_mul, first, integral_const, measureReal_univ_eq_one, one_smul] at he
    unfold f at he
    simpa only [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] using he
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P A) (measure_ne_top Q A)).mp
  change P.real A = Q.real A
  rw [hi P (line_support P u hu hr), hi Q (line_support Q u hu' hr'), hb]

/-- Theorem 4.1, rank-one collapse and uniqueness. -/
theorem rank_one (hr : rank P = 1) :
    {c | ∃ Q, Represents Q (mean P) (moment P) ∧ chi Q = c} = {ceiling P} ∧ Atomic P := by
  obtain ⟨X,hx,hf,he⟩ := upper_atom P
  have h := line_unique P hr hx
  refine ⟨Set.ext ?_, h.symm ▸ hf⟩
  intro c
  constructor
  · rintro ⟨Q,hq,rfl⟩
    exact (congrArg chi ((line_unique P hr hq).symm.trans h)).trans he
  · rintro (rfl : c = ceiling P)
    exact ⟨X,hx,he⟩

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Topology TopologicalSpace

lemma unit_ne_zero (x : Sphere d) : x.val ≠ 0 := by
  intro h; simpa [h] using unit_norm x

/-- A finite forbidden list cannot isolate a point of the supporting sphere. -/
lemma avoid (V : Submodule ℝ (Space d)) (hr : 2 ≤ Module.finrank ℝ V)
    (x : Sphere d) (hx : x.val ∈ V) (ε : ℝ) (hε : 0 < ε)
    (F : Set (Sphere d)) (hf : F.Finite) :
    ∃ y : Sphere d, y.val ∈ V ∧ dist x y < ε ∧ y ∉ F := by
  let L := Submodule.span ℝ {x.val}
  have hnl : ¬ V ≤ L := by
    intro h
    have hh := hr.trans (Submodule.finrank_mono h)
    rw [show Module.finrank ℝ L = 1 from finrank_span_singleton (unit_ne_zero x)] at hh
    omega
  obtain ⟨u, hu, hnu⟩ := Set.not_subset.mp (show ¬ (V : Set (Space d)) ⊆ (L : Set (Space d)) from hnl)
  have hnx : x.val ∈ L := Submodule.subset_span (mem_singleton _)
  have haux (t : ℝ) (ht : t ≠ 0) (h : x.val + t • u ∈ L) : False := by
    apply hnu
    have hh := L.smul_mem t⁻¹ (L.sub_mem h hnx)
    simpa [inv_smul_smul₀ ht] using hh
  let f := fun t : ℝ => x.val + t • u
  have hn (t) : ‖f t‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    by_cases h : t = 0
    · simpa [h, f] using unit_ne_zero x
    · exact fun he => haux t h (by change f t ∈ L; rw [he]; exact L.zero_mem)
  let g := fun t : ℝ => (⟨‖f t‖⁻¹ • f t, by
    simp [norm_smul, hn t]⟩ : Sphere d)
  have hg : Continuous g := by
    have hc : Continuous f := by unfold f; fun_prop
    exact ((hc.norm.inv₀ hn).smul hc).subtype_mk _
  have h0 : g 0 = x := Subtype.ext (by simp [g, f])
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 x) := h0 ▸ hg.continuousWithinAt
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), dist x (g t) < ε :=
    (tendsto_const_nhds.dist hlim).eventually (gt_mem_nhds (by simpa using hε))
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ F, g t ≠ y := by
    apply (eventually_all_finite hf).mpr
    intro y _
    by_cases hy : x = y
    · subst y
      filter_upwards [self_mem_nhdsWithin] with t ht
      intro he
      apply haux t (ne_of_gt ht)
      have hh : ‖f t‖⁻¹ • f t ∈ L := by change (g t).val ∈ L; rw [he]; exact hnx
      simpa [smul_inv_smul₀ (hn t)] using L.smul_mem ‖f t‖ hh
    · exact hlim.eventually (eventually_ne_nhds hy)
  obtain ⟨t,ht,hy⟩ := (h1.and h2).exists
  exact ⟨g t, V.smul_mem _ (V.add_mem hx (V.smul_mem _ hu)), ht, fun h => hy _ h rfl⟩

lemma dense_oriented (V : Submodule ℝ (Space d)) (hr : 2 ≤ Module.finrank ℝ V)
    (hex : ∃ x : Sphere d, x.val ∈ V) :
    ∃ D : Set (Sphere d), (∀ x ∈ D, x.val ∈ V ∧ antipode x ∉ D) ∧
      ∀ x : Sphere d, x.val ∈ V → x ∈ closure D := by
  let X := {x : Sphere d // x.val ∈ V}
  haveI : Nonempty X := nonempty_subtype.mpr hex
  haveI : SecondCountableTopology X := Subtype.secondCountableTopology {x : Sphere d | x.val ∈ V}
  let z := denseSeq X
  let c := fun n : ℕ => (z n.unpair.1).val
  let r := fun n : ℕ => 1 / ((n.unpair.2 : ℝ) + 1)
  have h (n : ℕ) (g : ∀ m : ℕ, m < n → Sphere d) :=
    avoid V hr (c n) (z n.unpair.1).property (r n) (by unfold r; positivity)
      (range fun i : Fin n => antipode (g i i.isLt)) (finite_range _)
  let step := fun n g => (h n g).choose
  let y : ℕ → Sphere d := fun n => Nat.strongRecOn (motive := fun _ => Sphere d) n step
  have hy (n) : (y n).val ∈ V ∧ dist (c n) (y n) < r n ∧
      y n ∉ range (fun i : Fin n => antipode (y i)) := by
    have he : y n = step n (fun m _ => y m) := Nat.strongRecOn_eq step n
    rw [he]
    exact (h n (fun m _ => y m)).choose_spec
  refine ⟨range y, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨(hy n).1, ?_⟩
    rintro ⟨m, hm⟩
    rcases lt_trichotomy n m with hlt | rfl | hlt
    · exact (hy m).2.2 ⟨⟨n,hlt⟩, hm.symm⟩
    · have ha : (y n).val = -(y n).val := congrArg Subtype.val hm
      apply unit_ne_zero (y n)
      have hz : (2:ℝ) • (y n).val = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp ha
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    · exact (hy n).2.2 ⟨⟨m,hlt⟩, by simp [hm]⟩
  · intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨i,hi⟩ := (denseRange_denseSeq X).exists_dist_lt ⟨x,hx⟩ (half_pos hε)
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (half_pos hε)
    have hh := (hy (Nat.pair i j)).2.1
    simp only [c, r, Nat.unpair_pair] at hh
    change dist x (z i).val < ε / 2 at hi
    exact ⟨_, mem_range_self (f := y) (Nat.pair i j),
      (dist_triangle x (z i).val _).trans_lt (by linarith)⟩


/-- If all negative generators can be approximated, the finite-dimensional cone
already contains the negatives. A positive basis sum absorbs the small error. -/
lemma cone_exact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : AddSubmonoid E) (hc : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C)
    (hn : ∀ x ∈ C, -x ∈ C.topologicalClosure) (x : E) (hx : x ∈ C) : -x ∈ C := by
  classical
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℝ (C : Set E)
  let v : b → E := Subtype.val
  let V := Submodule.span ℝ (range v)
  have hV : V = Submodule.span ℝ (C : Set E) := by
    simpa [V, v, Subtype.range_coe] using hs
  have hsub : (C : Set E) ⊆ ↑V := by rw [hV]; exact Submodule.subset_span
  let B : Module.Basis b ℝ V := Module.Basis.span hi
  haveI : Finite b := hi.finite
  letI := Fintype.ofFinite b
  let u : V := ⟨x, hsub hx⟩
  let y := ∑ i, B i
  have hy : y.val ∈ C := by
    rw [show y = ∑ i, B i from rfl, Submodule.coe_sum]
    apply C.sum_mem
    intro i _
    rw [show (B i).val = i.val from Module.Basis.span_apply hi i]
    exact hb i.property
  have hcl : -u - y ∈ closure ((Subtype.val : V → E) ⁻¹' (C : Set E)) := by
    erw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_of_subset (show (C : Set E) ⊆ range (Subtype.val : V → E) by
        intro w hw; exact ⟨⟨w, hsub hw⟩, rfl⟩)]
    change -x - y.val ∈ C.topologicalClosure
    rw [sub_eq_add_neg]
    exact C.topologicalClosure.add_mem (hn _ hx) (hn _ hy)
  have hnear : ∀ᶠ z in 𝓝 (-u-y), ∀ i, 0 < B.coord i (-u-z) := by
    apply eventually_all.mpr
    intro i
    have ht : Continuous (fun z => B.coord i (-u-z)) :=
      (B.coord i).continuous_of_finiteDimensional.comp (continuous_const.sub continuous_id)
    apply ht.continuousAt.eventually (lt_mem_nhds _)
    simp [y, map_sum, Module.Basis.coord_apply]
  obtain ⟨z,hz,hpos⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hnear).exists
  have he : (-u-z).val ∈ C := by
    rw [← B.sum_repr (-u-z), Submodule.coe_sum]
    apply C.sum_mem
    intro i _
    rw [Submodule.coe_smul_of_tower, show (B i).val = i.val from Module.Basis.span_apply hi i]
    exact hc _ (hpos i).le _ (hb i.property)
  have ht : -x - z.val + z.val ∈ C := C.add_mem he hz
  rwa [sub_add_cancel] at ht


variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

def blockForm (a : ℝ) (v : Space d) := a ^ 2 + 2 * a * ⟪v,mean P⟫ + ⟪v,moment P v⟫

lemma block_solve (hs : score P < 1) (x : Sphere d) (hx : x.val ∈ LinearMap.range (moment P)) :
    ∃ (u : ℝ) (z : Space d), u + ⟪z,mean P⟫ = 1 ∧ u • mean P + moment P z = x.val := by
  obtain ⟨w, hw⟩ := hx
  let u := (1 - ⟪w,mean P⟫) / (1 - score P)
  refine ⟨u, w - u • q P, ?_, ?_⟩
  · rw [inner_sub_left, real_inner_smul_left]
    have hh : u * (1 - score P) = 1 - ⟪w,mean P⟫ := div_mul_cancel₀ _ (by linarith)
    unfold score at hh
    linarith
  · rw [map_sub, map_smul, moment_q, hw, add_sub_cancel]

lemma extract_bound (hs : score P < 1) (x : Sphere d)
    (hx : x.val ∈ LinearMap.range (moment P)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a v, r * (a + proj v x) ^ 2 ≤ (1+r) * blockForm P a v := by
  obtain ⟨u,z,hu,hz⟩ := block_solve P hs x hx
  have h : ∀ a v, 0 ≤ blockForm P a v :=
    (block_of_pinv (moment_psd P) (mean_mem P) (score_le P)).2
  let k := blockForm P u z
  have hk : 0 ≤ k := h _ _
  let r := (1+k)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hrk : r * (1+k) = 1 := inv_mul_cancel₀ (by linarith)
  refine ⟨r, hr, ?_⟩
  intro a v
  let l := a + proj v x
  have he : l = a * u + a * ⟪z,mean P⟫ + u * ⟪v,mean P⟫ + ⟪v,moment P z⟫ := by
    unfold l proj
    rw [← hz, inner_add_right, real_inner_smul_right]
    linear_combination -a * hu
  have hh (t : ℝ) : 0 ≤ blockForm P a v - 2*t*l + t^2*k := by
    have hh' := h (a - t*u) (v - t • z)
    unfold k blockForm at *
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right] at hh'
    rw [show ⟪z,moment P v⟫ = ⟪v,moment P z⟫ by rw [← symmetric P, real_inner_comm]] at hh'
    rw [he]
    nlinarith only [hh']
  change r * l ^ 2 ≤ _
  have eq : (r*l)^2*k = r*l^2 - (r*l)^2 := by
    linear_combination r*l^2 * hrk
  have h' := hh (r*l)
  rw [eq] at h'
  nlinarith only [h', sq_nonneg (r*l), mul_nonneg hr.le (h a v)]

/-- Removing a small amount of mass at any supporting direction preserves
feasibility after normalization, including for a singular moment tensor. -/
lemma extract_atom (hs : score P < 1) (x : Sphere d)
    (hx : x.val ∈ LinearMap.range (moment P)) :
    ∃ (r : ℝ) (Q : Measure (Sphere d)), 0 < r ∧ Atomic Q ∧
      Represents Q ((1+r) • mean P - r • x.val) ((1+r) • moment P - r • outer x.val) ∧
      ∀ᵐ y ∂Q, y.val ∈ LinearMap.range (moment P) := by
  obtain ⟨r,hr,h⟩ := extract_bound P hs x hx
  let M := (1+r) • moment P - r • outer x.val
  have hm (v w) : ⟪w, M v⟫ = (1+r) * ⟪w,moment P v⟫ - r * (proj v x * proj w x) := by
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      real_inner_smul_right, outer_eval, proj]
  have ht : TraceOne M := by
    intro B
    have he : ∑ i, proj (B i) x * proj (B i) x = 1 := by
      simpa [proj, Real.norm_eq_abs, sq] using B.sum_sq_norm_inner_right x.val
    simp_rw [hm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, trace_one P B, he]
    ring
  have hy : BlockPSD ((1+r) • mean P - r • x.val) M := by
    constructor
    · intro v w
      rw [real_inner_comm, hm, hm, ← symmetric P, real_inner_comm (moment P w), mul_comm (proj v x)]
    · intro a v
      rw [hm, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have hh := h a v
      unfold blockForm proj at *
      nlinarith only [hh]
  obtain ⟨Q, hQ, hf⟩ := atomic_of_block _ _ ht hy
  refine ⟨r, Q, hr, hf, hQ, ?_⟩
  obtain ⟨hprob, _, hm'⟩ := hQ
  filter_upwards [range_support Q] with y hy'
  rw [hm'] at hy'
  obtain ⟨v, hv⟩ := hy'
  rw [← hv]
  exact (LinearMap.range (moment P)).sub_mem
    ((LinearMap.range _).smul_mem _ (LinearMap.mem_range_self _ v))
    ((LinearMap.range _).smul_mem _ ((LinearMap.range _).smul_mem _ hx))

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped NNReal

abbrev DataSpace (d : ℕ) := Space d × (Space d →L[ℝ] Space d)
variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

def shift (x : Sphere d) : DataSpace d :=
  (x.val - mean P, LinearMap.toContinuousLinearMap (outer x.val - moment P))

lemma shift_cont : Continuous (shift P) := by
  have h : Continuous (fun x : Sphere d =>
      (ContinuousLinearMap.smulRightL ℝ (Space d) (Space d)) (innerSL ℝ x.val) x.val) :=
    ((ContinuousLinearMap.smulRightL ℝ (Space d) (Space d)).continuous.comp
      ((innerSL ℝ).continuous.comp continuous_subtype_val)).clm_apply continuous_subtype_val
  have hc : Continuous (fun x : Sphere d => LinearMap.toContinuousLinearMap (outer x.val)) := h
  exact (continuous_subtype_val.sub (continuous_const (y := mean P))).prodMk
    (hc.sub (continuous_const (y := LinearMap.toContinuousLinearMap (moment P))))

lemma shift_eval (v w : Space d) (x : Sphere d) :
    ⟪w,(shift P x).2 v⟫ = proj v x * proj w x - ⟪w, moment P v⟫ := by
  change ⟪w, outer x.val v - moment P v⟫ = _
  rw [inner_sub_right, outer_eval]; rfl

lemma shift_eval_fst (v : Space d) (x : Sphere d) :
    ⟪v,(shift P x).1⟫ = proj v x - ⟪v, mean P⟫ := inner_sub_right _ _ _

lemma shift_sum (Q : Measure (Sphere d)) [IsProbabilityMeasure Q]
    {A : Finset (Sphere d)} (ha : ∀ᵐ x ∂Q, x ∈ A) :
    ∑ x ∈ A, Q.real {x} • shift P x =
      (mean Q - mean P, LinearMap.toContinuousLinearMap (moment Q - moment P)) := by
  apply Prod.ext
  · apply ext_inner_left ℝ
    intro v
    simp only [Prod.fst_sum, Prod.smul_fst, inner_sum, real_inner_smul_right, shift_eval_fst,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, finite_mass Q ha, one_mul, inner_sub_right]
    rw [← finite_integral Q (intCont Q (continuous_proj v)) ha, first]
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℝ
    intro w
    simp only [Prod.snd_sum, Prod.smul_snd, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, inner_sum, real_inner_smul_right, shift_eval, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, finite_mass Q ha, one_mul]
    rw [← finite_integral Q (intCont Q ((continuous_proj v).mul (continuous_proj w))) ha, second,
      ← inner_sub_right]
    rfl

omit [IsProbabilityMeasure P] in
lemma mass_zero {D : Set (Sphere d)} (h : ∀ᵐ x ∂P, x ∈ D)
    {x : Sphere d} (hx : x ∉ D) : P.real {x} = 0 := by
  rw [measureReal_def, measure_mono_null (singleton_subset_iff.mpr hx) (ae_iff.mp h),
    ENNReal.toReal_zero]

lemma shift_neg (hs : score P < 1) (D : Set (Sphere d))
    (hd : ∀ x : Sphere d, x.val ∈ LinearMap.range (moment P) → x ∈ closure D)
    (x : Sphere d) (hx : x.val ∈ LinearMap.range (moment P)) :
    -(shift P x) ∈ (Submodule.span ℝ≥0 (shift P '' D)).topologicalClosure := by
  let C := Submodule.span ℝ≥0 (shift P '' D)
  obtain ⟨r,Q,hr,hf,⟨hq,hb,hm⟩,hv⟩ := extract_atom P hs x hx
  obtain ⟨A,ha,_⟩ := finite_carrier Q hf
  have ht : ∑ y ∈ A, Q.real {y} • shift P y ∈ C.topologicalClosure := by
    apply C.topologicalClosure.sum_mem
    intro y _
    by_cases hy : y.val ∈ LinearMap.range (moment P)
    · have h : shift P y ∈ C.topologicalClosure :=
        closure_mono (show shift P '' D ⊆ (C : Set _) from Submodule.subset_span)
          (mem_closure_image (shift_cont P).continuousAt (hd y hy))
      exact C.topologicalClosure.smul_mem (⟨Q.real {y}, measureReal_nonneg⟩ : ℝ≥0) h
    · rw [mass_zero Q hv hy]
      erw [zero_smul ℝ (shift P y)]
      exact C.topologicalClosure.zero_mem
  rw [shift_sum P Q ha, hb, hm] at ht
  have he : ((1+r) • mean P - r • x.val - mean P,
      LinearMap.toContinuousLinearMap ((1+r) • moment P - r • outer x.val - moment P)) =
      r • (-shift P x) := by
    apply Prod.ext
    · change (1+r) • mean P - r • x.val - mean P = r • (-(x.val - mean P))
      rw [add_smul, one_smul, neg_sub, smul_sub]
      abel
    · apply ContinuousLinearMap.ext
      intro v
      change (1+r) • moment P v - r • outer x.val v - moment P v =
        r • (-(outer x.val v - moment P v))
      rw [add_smul, one_smul, neg_sub, smul_sub]
      abel
  rw [he] at ht
  have ht' : r⁻¹ • r • (-shift P x) ∈ C.topologicalClosure :=
    C.topologicalClosure.smul_mem (⟨r⁻¹, by positivity⟩ : ℝ≥0) ht
  rwa [inv_smul_smul₀ hr.ne'] at ht'

lemma shift_cancel (hs : score P < 1) (D : Set (Sphere d))
    (hsub : ∀ x ∈ D, x.val ∈ LinearMap.range (moment P))
    (hd : ∀ x : Sphere d, x.val ∈ LinearMap.range (moment P) → x ∈ closure D)
    (x : Sphere d) (hx : x ∈ D) :
    -(shift P x) ∈ Submodule.span ℝ≥0 (shift P '' D) := by
  let C := Submodule.span ℝ≥0 (shift P '' D)
  apply cone_exact C.toAddSubmonoid _ _ _ (Submodule.subset_span (mem_image_of_mem _ hx))
  · intro r hr y hy
    exact C.smul_mem (⟨r,hr⟩ : ℝ≥0) hy
  · intro z hz
    change -z ∈ C.topologicalClosure
    change z ∈ Submodule.span ℝ≥0 (shift P '' D) at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,hw,rfl⟩ := hy
      exact shift_neg P hs D hd w (hsub w hw)
    | zero => rw [neg_zero]; exact C.topologicalClosure.zero_mem
    | add a b _ _ ha hb => rw [neg_add]; exact C.topologicalClosure.add_mem ha hb
    | smul a b _ hb => erw [NNReal.smul_def, ← smul_neg (a : ℝ) b]; exact C.topologicalClosure.smul_mem a hb


set_option synthInstance.maxHeartbeats 100000 in
lemma oriented_atom {ι : Type} [Fintype ι] (x : ι → Sphere d) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ht : 0 < ∑ i, a i)
    (hc : ∑ i, a i • shift P (x i) = 0)
    (hd : ∀ i j, antipode (x i) ≠ x j) :
    ∃ Q, Represents Q (mean P) (moment P) ∧ Atomic Q ∧ chi Q = 0 := by
  let t := ∑ i, a i
  let b := fun i => t⁻¹ * a i
  have hb (i) : 0 ≤ b i := mul_nonneg (inv_nonneg.mpr ht.le) (ha i)
  have hs : ∑ i, b i = 1 := by unfold b; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ ht.ne'
  have he : ∑ i, b i • shift P (x i) = 0 := by
    unfold b
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hc, smul_zero]
  let Q := ∑ i, ENNReal.ofReal (b i) • Measure.dirac (x i)
  haveI hq : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, Measure.finset_sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i), hs, ENNReal.ofReal_one]
  have hD : ∀ᵐ y ∂Q, y ∈ range x := by
    rw [ae_iff, Measure.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hh : ∀ᵐ y ∂Measure.dirac (x i), y ∈ range x := by
      rw [ae_dirac_eq]; exact mem_range_self i
    rw [Measure.smul_apply, ae_iff.mp hh, smul_zero]
  have hf : Atomic Q := ⟨_, finite_range x, hD⟩
  have hi (f : Sphere d → ℝ) (h : Continuous f) :
      (∫ y, f y ∂Q) = ∑ i, b i * f (x i) := by
    unfold Q
    rw [integral_finset_sum_measure (fun i _ => (intCont (Measure.dirac (x i)) h).smul_measure
      ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hb i), smul_eq_mul, integral_dirac]
  refine ⟨Q, represents_iff.mpr ⟨?_, ?_⟩, hf, ?_⟩
  · intro v
    rw [hi _ (continuous_proj _)]
    have hz := congrArg (fun p : DataSpace d => ⟪v,p.1⟫) he
    simp only [Prod.fst_sum, Prod.smul_fst, inner_sum, real_inner_smul_right, shift_eval_fst,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, Prod.fst_zero,
      inner_zero_right] at hz
    exact sub_eq_zero.mp hz
  · intro v w
    rw [hi _ ((continuous_proj v).mul (continuous_proj w))]
    have hz := congrArg (fun p : DataSpace d => ⟪w,p.2 v⟫) he
    simp only [Prod.snd_sum, Prod.smul_snd, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, inner_sum, real_inner_smul_right, shift_eval, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, Prod.snd_zero,
      ContinuousLinearMap.zero_apply, inner_zero_right] at hz
    exact sub_eq_zero.mp hz
  · obtain ⟨A,hA,hR⟩ := finite_carrier Q hf
    rw [finite_chi Q hA hR]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y ∈ range x
    · obtain ⟨i,rfl⟩ := hy
      have hz : antipode (x i) ∉ range x := fun ⟨j,hj⟩ => hd i j hj.symm
      rw [mass_zero Q hD hz, mul_zero, Real.sqrt_zero]
    · rw [mass_zero Q hD hy, zero_mul, Real.sqrt_zero]

/-- Theorem 4.1. Existence of the lower endpoint with the full tensor fixed. -/
theorem lower_atom (hr : 2 ≤ rank P) :
    ∃ Q, Represents Q (mean P) (moment P) ∧ Atomic Q ∧ chi Q = 0 := by
  rcases (score_le P).eq_or_lt with he | hs
  · obtain ⟨Q,hQ,hf,h⟩ := upper_atom P
    exact ⟨Q,hQ,hf,by rw [h, ceiling, he, sub_self, Real.sqrt_zero]⟩
  obtain ⟨D,ho,hd⟩ := dense_oriented _ hr (range_support P).exists
  obtain ⟨u,hu⟩ := (range_support P).exists
  obtain ⟨x, hx, _⟩ := Metric.mem_closure_iff.mp (hd u hu) 1 zero_lt_one
  obtain ⟨T,hT,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ≥0).mp
    (shift_cancel P hs D (fun y hy => (ho y hy).1) hd x hx)
  let f : Option T → Sphere d := fun i => i.elim x Subtype.val
  let a : Option T → ℝ := fun i => i.elim 1 (fun j => (c j : ℝ))
  have hmem (i) : f i ∈ D := by
    cases i with
    | none => exact hx
    | some i => exact hT i.property
  have ha (i) : 0 ≤ a i := by
    cases i with
    | none => exact zero_le_one
    | some i => exact (c i).property
  apply oriented_atom P f a ha
  · exact Finset.sum_pos' (fun i _ => ha i) ⟨none, Finset.mem_univ _, zero_lt_one⟩
  · rw [Fintype.sum_option]
    simp only [NNReal.smul_def] at hc
    change (1:ℝ) • shift P x + ∑ i : T, (c i : ℝ) • shift P i.val = 0
    rw [one_smul, hc, add_neg_cancel]
  · intro i j he
    exact (ho _ (hmem i)).2 (he.symm ▸ hmem j)


omit [IsProbabilityMeasure P] in
lemma blend_ae (Q : Measure (Sphere d)) (a : ℝ) {p : Sphere d → Prop}
    (h : ∀ᵐ x ∂P, p x) (g : ∀ᵐ x ∂Q, p x) : ∀ᵐ x ∂blend a P Q, p x :=
  ae_add_measure_iff.mpr ⟨Measure.smul_absolutelyContinuous.ae_le h,
    Measure.smul_absolutelyContinuous.ae_le g⟩

lemma interpolate {X Y : Measure (Sphere d)}
    (hx : Represents X (mean P) (moment P)) (hy : Represents Y (mean P) (moment P))
    (fx : Atomic X) (fy : Atomic Y) (c : ℝ) (hc : c ∈ Icc (chi Y) (chi X)) :
    ∃ Q, Represents Q (mean P) (moment P) ∧ chi Q = c := by
  classical
  obtain ⟨hX,hb,hm⟩ := hx
  obtain ⟨hY,hb',hm'⟩ := hy
  obtain ⟨A,hA,gA⟩ := finite_carrier X fx
  obtain ⟨B,hB,gB⟩ := finite_carrier Y fy
  let T := A ∪ B
  let w := fun a : ℝ => fun x : Sphere d => a * X.real {x} + (1-a) * Y.real {x}
  let f := fun a => ∑ x ∈ T, Real.sqrt (w a x * w a (antipode x))
  have hf : Continuous f := by
    apply continuous_finset_sum
    intro i _
    unfold w
    fun_prop
  have h (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : chi (blend a X Y) = f a := by
    haveI := blend_prob ha.1 ha.2 X Y
    have h1 : ∀ᵐ x ∂blend a X Y, x ∈ T := blend_ae _ _ _
      (hA.mono fun _ hx => Finset.mem_union_left _ hx)
      (hB.mono fun _ hx => Finset.mem_union_right _ hx)
    have h2 : ∀ᵐ x ∂reversal (blend a X Y), x ∈ T := by
      rw [reverse_blend]
      exact blend_ae _ _ _ (gA.mono fun _ hx => Finset.mem_union_left _ hx)
        (gB.mono fun _ hx => Finset.mem_union_right _ hx)
    rw [finite_chi _ h1 h2]
    simp only [blend_mass _ _ ha.1 ha.2]
    rfl
  have hg : c ∈ Icc (f 0) (f 1) := by
    rw [← h 0 (left_mem_Icc.mpr zero_le_one), ← h 1 (right_mem_Icc.mpr zero_le_one)]
    simpa [blend] using hc
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hg
  haveI := blend_prob ha.1 ha.2 X Y
  refine ⟨_, represents_iff.mpr ⟨?_, ?_⟩, (h _ ha).trans he⟩
  · intro v
    rw [blend_int ha.1 ha.2 _ _ (continuous_proj v), first, first, hb, hb']
    ring
  · intro v w
    rw [blend_int ha.1 ha.2 _ _ ((continuous_proj v).mul (continuous_proj w)),
      second, second, hm, hm']
    ring

/-- Theorem 4.1. Exact range at prescribed spherical moments.
The arbitrary representative P names a feasible pair by Lemma 2.1. -/
theorem momentRange :
    (rank P = 1 → chi '' Fiber (mean P) (moment P) = {ceiling P} ∧ Atomic P) ∧
    (2 ≤ rank P → chi '' Fiber (mean P) (moment P) = Icc 0 (ceiling P) ∧
      (∃ Q ∈ Fiber (mean P) (moment P), Atomic Q ∧ chi Q = 0) ∧
      (∃ Q ∈ Fiber (mean P) (moment P), Atomic Q ∧ chi Q = ceiling P)) := by
  refine ⟨rank_one P, fun hr => ?_⟩
  obtain ⟨X,hx,fx,ex⟩ := upper_atom P
  obtain ⟨Y,hy,fy,ey⟩ := lower_atom P hr
  refine ⟨?_, ⟨Y,hy,fy,ey⟩, ⟨X,hx,fx,ex⟩⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨Q,hQ,rfl⟩
    haveI := (show Represents Q (mean P) (moment P) from hQ).choose
    exact ⟨chi_nonneg Q, (upper Q).trans_eq (same_ceiling P hQ)⟩
  · intro c hc
    exact interpolate P hx hy fx fy c (by rwa [ex,ey])

end AntipodalAffinity
end
