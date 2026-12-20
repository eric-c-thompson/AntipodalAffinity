import AntipodalAffinity.MomentRange
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped Pointwise

abbrev area := (volume : Measure (Space 3)).toSphere

/-- Normalized spherical surface area on the two-sphere. -/
def uniform : Measure (Sphere 3) := (area univ)⁻¹ • area

instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp
    (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

instance uniform_noAtoms : NoAtoms uniform := by
  constructor
  intro x
  have hn : Submodule.span ℝ {x.val} ≠ ⊤ := by
    intro h
    have hh := finrank_span_singleton (K := ℝ) (unit_ne_zero x)
    rw [h, finrank_top] at hh
    norm_num [Space] at hh
  rw [uniform, Measure.smul_apply, smul_eq_mul, area, Measure.toSphere_apply' _
    (measurableSet_singleton x)]
  suffices volume (Ioo (0:ℝ) 1 • Subtype.val '' ({x} : Set (Sphere 3))) = 0 by
    rw [this,mul_zero,mul_zero]
  apply measure_mono_null _ (Measure.addHaar_submodule _ _ hn)
  rintro _ ⟨a, _, _, ⟨y, hy, rfl⟩, rfl⟩
  obtain rfl := (mem_singleton_iff.mp hy)
  exact Submodule.smul_mem _ a (Submodule.subset_span (mem_singleton _))

instance uniform_open : uniform.IsOpenPosMeasure := by
  constructor
  intro s hs hn
  rw [uniform, Measure.smul_apply, smul_eq_mul, area, Measure.toSphere_apply' _ hs.measurableSet,
    ← Measure.toSphere_apply_aux _ s (⟨1, mem_Ioi.mpr zero_lt_one⟩ : Ioi (0:ℝ))]
  refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (mul_ne_zero ?_ ?_)
  · norm_num [Space]
  apply IsOpen.measure_ne_zero
  · exact isClosed_singleton.isOpen_compl.isOpenMap_subtype_val _
      ((hs.prod isOpen_Iio).preimage (homeomorphUnitSphereProd _).continuous)
  · exact ((hn.prod nonempty_Iio).preimage (homeomorphUnitSphereProd _).surjective).image _

theorem uniform_reverse : reversal uniform = uniform := by
  ext s hs
  rw [reversal, Measure.map_apply continuous_antipode.measurable hs, uniform,
    Measure.smul_apply, Measure.smul_apply, area, Measure.toSphere_apply' _
      (continuous_antipode.measurable hs), Measure.toSphere_apply' _ hs]
  have he : Ioo (0:ℝ) 1 • Subtype.val '' (antipode ⁻¹' s) =
      (-1:ℝ) • (Ioo (0:ℝ) 1 • Subtype.val '' s) := by
    rw [neg_smul_set, one_smul]
    ext x
    rw [Set.mem_neg]
    constructor
    · rintro ⟨a,ha,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨a,ha,_,⟨antipode y,hy,rfl⟩,by simp⟩
    · rintro ⟨a,ha,_,⟨y,hy,rfl⟩,h⟩
      exact ⟨a,ha,_,⟨antipode y,by simpa using hy,rfl⟩,by simp [h]⟩
  rw [he, Measure.addHaar_smul]
  norm_num [Space]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped Topology

abbrev Exponent (N : ℕ) := {k : Fin 3 → Fin (N+1) // ∑ i, (k i).val ≤ N}

def mon {N : ℕ} (k : Exponent N) (x : Sphere 3) : ℝ :=
  ∏ i, x.val i ^ (k.val i).val

@[fun_prop] lemma continuous_mon {N : ℕ} (k : Exponent N) : Continuous (mon k) := by
  unfold mon
  exact continuous_finset_prod _ fun i _ =>
    (((EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow _)

/-- Restrictions of polynomials of total degree at most N, in monomial coordinates. -/
def polys (N : ℕ) := Submodule.span ℝ (range (mon (N := N)))

def Matches (N : ℕ) (P : Measure (Sphere 3)) :=
  ∀ f ∈ polys N, ∫ x, f x ∂P = ∫ x, f x ∂uniform

lemma poly_cont {N : ℕ} {f : Sphere 3 → ℝ} (h : f ∈ polys N) : Continuous f := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨k,rfl⟩ := h; exact continuous_mon k
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx => exact (continuous_const (y := r)).smul hx

def centerMon (N : ℕ) (x : Sphere 3) (k : Exponent N) :=
  mon k x - ∫ y, mon k y ∂uniform
abbrev Directions (N : ℕ) := Submodule.span ℝ (range (centerMon N))
def feature (N : ℕ) (x : Sphere 3) : Directions N :=
  ⟨centerMon N x, Submodule.subset_span (mem_range_self _)⟩

@[fun_prop] lemma feature_cont (N : ℕ) : Continuous (feature N) :=
  (continuous_pi (fun k => (continuous_mon k).sub continuous_const)).subtype_mk _

def coord {N : ℕ} (k : Exponent N) : Directions N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k).comp (Directions N).subtypeL

lemma feature_coord (N : ℕ) (P : Measure (Sphere 3)) [IsProbabilityMeasure P]
    (k : Exponent N) :
    coord k (∫ x, feature N x ∂P) = (∫ x, mon k x ∂P) - ∫ x, mon k x ∂uniform := by
  rw [← (coord k).integral_comp_comm (intCont P (feature_cont N))]
  change (∫ x, mon k x - (∫ y, mon k y ∂uniform) ∂P) = _
  rw [integral_sub (intCont _ (continuous_mon k)) (integrable_const _)]
  simp

lemma feature_mean (N : ℕ) : (∫ x, feature N x ∂uniform) = 0 := by
  apply Subtype.ext
  funext k
  exact (feature_coord N _ k).trans (sub_self _)

lemma matching {N : ℕ} {P : Measure (Sphere 3)} [IsProbabilityMeasure P]
    (h : (∫ x, feature N x ∂P) = 0) : Matches N P := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hh =>
    obtain ⟨k,rfl⟩ := hh
    exact sub_eq_zero.mp (by rw [← feature_coord, h, map_zero])
  | zero => simp
  | add x y hx hy ix iy =>
    simp only [Pi.add_apply, integral_add (intCont _ (poly_cont hx)) (intCont _ (poly_cont hy)),
      ix, iy]
  | smul r x _ ix => simp only [Pi.smul_apply, integral_smul, ix]

abbrev Tests (N : ℕ) := ↥(Metric.sphere (0 : Directions N →L[ℝ] ℝ) 1)

lemma negative_test {N : ℕ} (l : Tests N) :
    ∃ x, l.val (feature N x) < 0 := by
  by_contra! hn
  have hc := l.val.continuous.comp (feature_cont N)
  have hz (x : Sphere 3) : l.val (feature N x) = 0 := by
    by_contra ha
    have h := integral_pos_of_integrable_nonneg_nonzero hc (intCont uniform hc) hn ha
    simp only [Function.comp_def, l.val.integral_comp_comm (intCont _ (feature_cont N)),
      feature_mean, map_zero, lt_self_iff_false] at h
  have he : l.val = 0 := by
    ext ⟨v,hv⟩
    change l.val ⟨v,hv⟩ = 0
    induction hv using Submodule.span_induction with
    | mem x h => obtain ⟨y,rfl⟩ := h; exact hz y
    | zero => exact map_zero l.val
    | add x y hx hy ix iy =>
      change l.val (⟨x,hx⟩ + ⟨y,hy⟩) = 0
      rw [map_add, ix, iy, add_zero]
    | smul r x hx ix =>
      change l.val (r • (⟨x,hx⟩ : Directions N)) = 0
      rw [map_smul,ix,smul_zero]
  simpa [he] using l.property


/-- Finitely many small spherical neighborhoods, disjoint from their antipodes.
Every nonzero test has a strict sign on some whole neighborhood. -/
lemma choose_caps (N : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (x : ι → Sphere 3) (r : ℝ), 0 < r ∧
    (∀ i j, 2*r < dist (x i) (antipode (x j))) ∧
    ∀ l : Tests N, ∃ i, ∀ y, dist y (x i) < r → l.val (feature N y) < 0 := by
  classical
  obtain ⟨x₀,_⟩ := (Eventually.of_forall (fun _ : Sphere 3 => True.intro) :
    ∀ᵐ _ ∂uniform, True).exists
  obtain ⟨D,ho,hd⟩ := dense_oriented (⊤ : Submodule ℝ (Space 3))
    (by norm_num [Space]) ⟨x₀, trivial⟩
  have hD : Dense D := fun x => hd x trivial
  haveI : Nonempty (Sphere 3) := ⟨x₀⟩
  obtain ⟨x₁,h₁⟩ := hD.nonempty
  have h (l : Tests N) : ∃ (x : Sphere 3) (ε : ℝ) (U : Set (Tests N)), x ∈ D ∧ 0 < ε ∧
      IsOpen U ∧ l ∈ U ∧ ∀ k ∈ U, ∀ y, dist y x < ε → k.val (feature N y) < 0 := by
    obtain ⟨x,hx,hl⟩ := hD.exists_mem_open
      (isOpen_lt (l.val.continuous.comp (feature_cont N)) (continuous_const (y := 0)))
      (negative_test l)
    have ht : {p : Tests N × Sphere 3 | p.1.val (feature N p.2) < 0} ∈ 𝓝 (l,x) :=
      (isOpen_lt ((continuous_subtype_val.comp continuous_fst).clm_apply
        ((feature_cont N).comp continuous_snd)) continuous_const).mem_nhds hl
    obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hv
    exact ⟨x,ε,interior u,hx,hε,isOpen_interior,mem_interior_iff_mem_nhds.mpr hu,
      fun _ hk _ hy => hs (mk_mem_prod (interior_subset hk) (he hy))⟩
  choose x ε U hx he hu hl hs using h
  letI := FiniteDimensional.proper ℝ (Directions N →L[ℝ] ℝ)
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover U hu
    (fun l _ => mem_iUnion.mpr ⟨l,hl l⟩)
  let z : Option ↥s → Sphere 3 := fun i => i.elim x₁ (fun j => x j.val)
  have hz (i) : z i ∈ D := by cases i with
    | none => exact h₁
    | some j => exact hx _
  have hd' : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, 2*r < dist (z i) (antipode (z j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hpos := dist_pos.mpr (show z i ≠ antipode (z j) from fun h =>
      (ho _ (hz j)).2 (h ▸ hz i))
    exact ((continuous_const.mul continuous_id).continuousAt.eventually_lt
      continuousAt_const (by simpa using hpos : (2:ℝ)*0 < _)).filter_mono nhdsWithin_le_nhds
  have he' : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : ↥s, r < ε i.val :=
    eventually_all.mpr fun i => (gt_mem_nhds (he _)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,⟨hsep,hr⟩,hr0⟩ := ((hd'.and he').and self_mem_nhdsWithin).exists
  refine ⟨Option ↥s,inferInstance,inferInstance,z,r,hr0,hsep,fun l => ?_⟩
  obtain ⟨i,hi,hli⟩ := mem_iUnion₂.mp (hcov (mem_univ l))
  exact ⟨some ⟨i,hi⟩,fun y hy => hs i l hli y (hy.trans (hr ⟨i,hi⟩))⟩

private lemma normal_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ r • x ∈ Metric.sphere (0 : E) 1 := by
  have h := norm_pos_iff.mpr hx
  exact ⟨‖x‖⁻¹,inv_pos.mpr h,by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']⟩

lemma balance {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Directions N)
    (hn : ∀ l : Tests N, ∃ i, l.val (v i) < 0) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • v i = 0 := by
  classical
  have h : (0 : Directions N) ∈ convexHull ℝ (range v) := by
    by_contra ha
    obtain ⟨l,u,hu,hv⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
      (finite_range v).isCompact_convexHull.isClosed ha
    change Directions N →L[ℝ] ℝ at l
    rw [map_zero] at hu
    have hp (i) := hu.trans (hv (v i) (subset_convexHull _ _ (mem_range_self i)))
    have hl : l ≠ 0 := by
      intro hh
      simpa [hh] using hp (Classical.arbitrary ι)
    obtain ⟨r,hr,he⟩ := normal_test (E := Directions N →L[ℝ] ℝ) l hl
    obtain ⟨i,hi⟩ := hn ⟨_,he⟩
    exact (mul_pos hr (hp i)).not_ge hi.le
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,ht,hs⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht] at hs
  refine ⟨fun i => if i ∈ s then w i else 0,fun i => ?_,?_,?_⟩
  · dsimp only; split
    · exact hw i ‹_›
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ht]
  · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, hs]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

def antiEquiv : Sphere d ≃ᵐ Sphere d :=
  ⟨⟨antipode,antipode,antipode_twice,antipode_twice⟩, continuous_antipode.measurable,
    continuous_antipode.measurable⟩

variable (P : Measure (Sphere d)) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma reverse_symm : reversal (symmMeasure P) = symmMeasure P := by
  rw [symmMeasure, reversal, Measure.map_smul, Measure.map_add _ _ continuous_antipode.measurable]
  change _ • (reversal P + reversal (reversal P)) = _
  rw [reverse_twice,add_comm]

/-- The canonical likelihood bias is odd modulo a symmetric null set. -/
lemma bias_odd : ∀ᵐ x ∂symmMeasure P, bias P (antipode x) = -bias P x := by
  have h := (antiEquiv (d := d)).measurableEmbedding.rnDeriv_map (reversal P) (symmMeasure P)
  change (fun x => (reversal (reversal P)).rnDeriv (reversal (symmMeasure P)) (antipode x))
    =ᵐ[symmMeasure P] _ at h
  rw [reverse_twice, reverse_symm] at h
  filter_upwards [h, density_sum P] with x hx he
  simp only [bias,density,hx] at *
  linarith

lemma odd_version : ∃ h : Sphere d → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
    (∀ x, h (antipode x) = -h x) ∧ h =ᵐ[symmMeasure P] bias P := by
  let g x := (bias P x - bias P (antipode x)) / 2
  have hm : Measurable g := ((measurable_bias P).sub
    ((measurable_bias P).comp continuous_antipode.measurable)).div_const _
  refine ⟨fun x => if |g x| ≤ 1 then g x else 0,
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const) hm measurable_const, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    split
    · assumption
    · simp
  · intro x
    have he : g (antipode x) = -g x := by unfold g; rw [antipode_twice]; ring
    simp [he]; split <;> simp
  · filter_upwards [bias_odd P,abs_bias P] with x hx hb
    have he : g x = bias P x := by unfold g; rw [hx]; ring
    simp [he,hb]


/-- The two degenerate sections in Theorem 3.1 carry identical symmetrized mass. -/
theorem degenerate_mass (he : chi P = ceiling P) (hs : radius P = ‖q P‖)
    (hp : 0 < radius P) : ∃ u : Sphere d,
    (∀ᵐ x ∂symmMeasure P, x = u ∨ x = antipode u) ∧
    (symmMeasure P).real {u} = 1/2 ∧ (symmMeasure P).real {antipode u} = 1/2 := by
  classical
  obtain ⟨u,h₁,h₂⟩ := degenerate P hs hp
  have ha : ∀ᵐ x ∂symmMeasure P, x = u ∨ x = antipode u :=
    (section_support P he).mono fun x h => h.imp (h₁ x).mp (h₂ x).mp
  have hne : u ≠ antipode u := fun h => by
    have h' := (h₂ u).mpr h
    linarith [(h₁ u).mpr rfl]
  have hx := finite_mass (symmMeasure P) (A := {u,antipode u}) (by simpa using ha)
  have hy := reverse_single (symmMeasure P) u
  rw [reverse_symm] at hy
  simp [hne] at hx
  exact ⟨u,ha,by linarith,by linarith⟩

/-- Change from the canonical symmetrization to any sigma-finite common reference. -/
lemma chi_ref {T : Measure (Sphere d)} [SigmaFinite T] (hp : P ≪ T) (hq : reversal P ≪ T) :
    chi P = ∫ x, Real.sqrt (density P T x * density (reversal P) T x) ∂T := by
  have hs : symmMeasure P ≪ T := (hp.add_left hq).smul_left _
  change (∫ x, Real.sqrt (density P (symmMeasure P) x *
    density (reversal P) (symmMeasure P) x) ∂symmMeasure P) = _
  rw [← integral_rnDeriv_smul hs]
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := T) (ac_symm P),
    Measure.rnDeriv_mul_rnDeriv (κ := T) (reversal_ac P)] with x hx hy
  simp only [Pi.mul_apply] at hx hy
  simp only [density,← hx,← hy,ENNReal.toReal_mul,smul_eq_mul]
  rw [mul_mul_mul_comm, ← sq, mul_comm (_ * _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ENNReal.toReal_nonneg]

def areaLaw (p : Sphere 3 → ℝ) := uniform.withDensity fun x => ENNReal.ofReal (p x)

variable {p : Sphere 3 → ℝ}

lemma areaLaw_int (hp : Measurable p) (hn : ∀ x, 0 ≤ p x)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sphere 3 → E) :
    (∫ x, f x ∂areaLaw p) = ∫ x, p x • f x ∂uniform := by
  rw [areaLaw, integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

lemma areaLaw_prob (hn : ∀ x, 0 ≤ p x) (hi : (∫ x, p x ∂uniform) = 1) :
    IsProbabilityMeasure (areaLaw p) := by
  constructor
  rw [areaLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : Integrable p uniform := by
    by_contra hh
    rw [integral_undef hh] at hi
    exact zero_ne_one hi
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall hn), hi, ENNReal.ofReal_one]

lemma chi_areaLaw (hp : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (hi : (∫ x, p x ∂uniform) = 1) :
    chi (areaLaw p) = ∫ x, Real.sqrt (p x * p (antipode x)) ∂uniform := by
  letI := areaLaw_prob hn hi
  have ha : areaLaw p ≪ uniform := withDensity_absolutelyContinuous _ _
  have hb : reversal (areaLaw p) ≪ uniform := by
    conv_rhs => rw [← uniform_reverse]
    exact ha.map continuous_antipode.measurable
  rw [chi_ref _ ha hb]
  have h := (antiEquiv (d := 3)).measurableEmbedding.rnDeriv_map (reversal (areaLaw p)) uniform
  change (fun x => (reversal (reversal (areaLaw p))).rnDeriv (reversal uniform) (antipode x))
    =ᵐ[uniform] _ at h
  rw [reverse_twice,uniform_reverse] at h
  have hd : (areaLaw p).rnDeriv uniform =ᵐ[uniform] fun x => ENNReal.ofReal (p x) :=
    Measure.rnDeriv_withDensity _ hp.ennreal_ofReal
  have hr : ∀ᵐ x ∂uniform, (areaLaw p).rnDeriv uniform (antipode x) =
      ENNReal.ofReal (p (antipode x)) := by
    refine ae_of_ae_map (p := fun y => (areaLaw p).rnDeriv uniform y = ENNReal.ofReal (p y))
      continuous_antipode.measurable.aemeasurable ?_
    rw [← reversal, uniform_reverse]
    exact hd
  apply integral_congr_ae
  filter_upwards [h, hd, hr] with x hx hy hz
  simp only [density,hy,← hx,hz,ENNReal.toReal_ofReal (hn _)]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped ContDiff

/-- A smooth ambient extension supplies a smooth function on the sphere. -/
def Smooth (p : Sphere 3 → ℝ) := ∃ f : Space 3 → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, p x = f x.val

lemma Smooth.cont {p : Sphere 3 → ℝ} (h : Smooth p) : Continuous p := by
  obtain ⟨f,hf,he⟩ := h
  rw [funext he]
  exact hf.continuous.comp continuous_subtype_val

lemma cap_kernel (x : Sphere 3) (r : ℝ) (hr : 0 < r) :
    ∃ f : Space 3 → ℝ, ContDiff ℝ ∞ f ∧ (∀ y, 0 ≤ f y) ∧
      0 < f x.val ∧ (∀ y, r ≤ dist y x.val → f y = 0) ∧
      (∫ y : Sphere 3, f y.val ∂uniform) = 1 := by
  let b : ContDiffBump x.val := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let m := ∫ y : Sphere 3, b y.val ∂uniform
  have hb : ContDiff ℝ ∞ (b : Space 3 → ℝ) := b.contDiff
  have hc := hb.continuous.comp (continuous_subtype_val (p := fun y => y ∈
    Metric.sphere (0 : Space 3) 1))
  have hx : 0 < b x.val := b.pos_of_mem_ball (Metric.mem_ball_self hr)
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero hc (intCont uniform hc)
    (fun _ => b.nonneg) hx.ne'
  refine ⟨fun y => m⁻¹ * b y,contDiff_const.mul hb,
    fun _ => mul_nonneg (inv_nonneg.mpr hm.le) b.nonneg,mul_pos (inv_pos.mpr hm) hx,
    fun y h => by dsimp only; rw [b.zero_of_le_dist h,mul_zero],?_⟩
  rw [integral_const_mul]; exact inv_mul_cancel₀ hm.ne'

/-- Theorem 6.1, smooth nonnegative endpoint. Balance the integrals of
the caps themselves, so no limiting argument is needed for the moments. -/
theorem smooth_zero (N : ℕ) :
    ∃ p : Sphere 3 → ℝ, Smooth p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x, p x ∂uniform) = 1 ∧
      Matches N (areaLaw p) ∧ chi (areaLaw p) = 0 := by
  obtain ⟨ι,fi,ni,x,r,hr,hs,h⟩ := choose_caps N
  choose b hb hn hp hz hu using fun i => cap_kernel (x i) r hr
  let f (i : ι) (y : Sphere 3) := b i y.val
  have hc (i) : Continuous (f i) := (hb i).continuous.comp continuous_subtype_val
  let v (i : ι) := ∫ y, f i y • feature N y ∂uniform
  have hneg (l : Tests N) : ∃ i, l.val (v i) < 0 := by
    obtain ⟨i,hi⟩ := h l
    let g (y : Sphere 3) := -(f i y * l.val (feature N y))
    have hg : Continuous g := ((hc i).mul (l.val.continuous.comp (feature_cont N))).neg
    have hnn : 0 ≤ g := by
      intro y
      change 0 ≤ -(f i y * l.val (feature N y))
      by_cases hy : dist y (x i) < r
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hn _ _) (hi y hy).le)
      · simp [f,hz i y.val (le_of_not_gt hy)]
    have hpp : 0 < g (x i) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg (hp i) (hi (x i) (by simpa)))
    have hpos := integral_pos_of_integrable_nonneg_nonzero hg (intCont uniform hg) hnn hpp.ne'
    refine ⟨i,?_⟩
    unfold v
    rw [← l.val.integral_comp_comm (intCont _ ((hc i).smul (feature_cont N)))]
    simp only [map_smul,smul_eq_mul]
    exact neg_pos.mp (by rw [← integral_neg]; exact hpos)
  obtain ⟨a,ha,ht,hv⟩ := balance v hneg
  let p (y : Sphere 3) := ∑ i, a i * f i y
  have hsm : Smooth p := ⟨fun y => ∑ i, a i * b i y,
    ContDiff.sum fun i _ => contDiff_const.mul (hb i),fun _ => rfl⟩
  have hnn (y) : 0 ≤ p y := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hn _ _)
  have hm : (∫ y, p y ∂uniform) = 1 := by
    unfold p
    rw [integral_finset_sum _ fun i _ => intCont _ (continuous_const.mul (hc i))]
    simp only [integral_const_mul,f,hu,mul_one,ht]
  haveI := areaLaw_prob hnn hm
  refine ⟨p,hsm,hnn,hm,?_,?_⟩
  · apply matching
    rw [areaLaw_int hsm.cont.measurable hnn]
    simp only [p,Finset.sum_smul,mul_smul]
    rw [integral_finset_sum _ fun i _ => intCont _
      (continuous_const.smul ((hc i).smul (feature_cont N)))]
    simp only [integral_smul]
    exact hv
  · rw [chi_areaLaw hsm.cont.measurable hnn hm]
    have hd (y : Sphere 3) : p y * p (antipode y) = 0 := by
      unfold p
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hy : r ≤ dist y (x i)
      · simp [f,hz i y.val hy]
      have hy' : r ≤ dist (antipode y) (x j) := by
        have he : dist (antipode y) (x j) = dist y (antipode (x j)) := by
          change dist (-y.val) (x j).val = dist y.val (-(x j).val)
          rw [← dist_neg_neg y.val,neg_neg]
        rw [he]
        linarith [hs i j, dist_triangle (x i) y (antipode (x j)),dist_comm (x i) y]
      simp [f,hz j (antipode y).val hy']
    simp [hd]


lemma chi_unit (P : Measure (Sphere 3)) [IsProbabilityMeasure P] : chi P ∈ Icc (0:ℝ) 1 :=
  ⟨chi_nonneg P,by nlinarith [deficit_nonneg P,score_nonneg P]⟩

lemma chi_positive {p : Sphere 3 → ℝ} (hc : Continuous p) (hp : ∀ x, 0 < p x)
    (hi : (∫ x, p x ∂uniform) = 1) : 0 < chi (areaLaw p) := by
  rw [chi_areaLaw hc.measurable (fun x => (hp x).le) hi]
  obtain ⟨x,_⟩ := (Eventually.of_forall (fun _ : Sphere 3 => True.intro) :
    ∀ᵐ _ ∂uniform, True).exists
  have h := (hc.mul (hc.comp continuous_antipode)).sqrt
  exact integral_pos_of_integrable_nonneg_nonzero h (intCont _ h) (fun _ => Real.sqrt_nonneg _)
    (Real.sqrt_pos.mpr (mul_pos (hp x) (hp (antipode x)))).ne'

lemma smooth_positive (N : ℕ) (c : ℝ) (hc : c ∈ Ioc (0:ℝ) 1) :
    ∃ p : Sphere 3 → ℝ, Smooth p ∧ (∀ x, 0 < p x) ∧ (∫ x, p x ∂uniform) = 1 ∧
      Matches N (areaLaw p) ∧ chi (areaLaw p) = c := by
  obtain ⟨p,hsm,hn,hi,hm,hz⟩ := smooth_zero N
  have hp := hsm.cont
  let f (t : ℝ) (x : Sphere 3) := t + (1-t) * p x
  let g t x := Real.sqrt (f t x * f t (antipode x))
  let F t := ∫ x, g t x ∂uniform
  have hF : Continuous F := by
    have h : Continuous (Function.uncurry g) := by
      unfold Function.uncurry g f
      fun_prop
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := uniform) h isCompact_univ
  have h0 : F 0 = 0 := by
    rw [chi_areaLaw hp.measurable hn hi] at hz
    simpa [F,g,f] using hz
  have h1 : F 1 = 1 := by simp [F,g,f]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show c ∈ Icc (F 0) (F 1) by rw [h0,h1]; exact ⟨hc.1.le,hc.2⟩)
  have ht' : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h,h0] at he; exact hc.1.ne he)
  have hpos (x) : 0 < f t x := add_pos_of_pos_of_nonneg ht'
    (mul_nonneg (sub_nonneg.mpr ht.2) (hn _))
  have hs : Smooth (f t) := by
    obtain ⟨u,hu,he'⟩ := hsm
    exact ⟨fun y => t + (1-t)*u y,contDiff_const.add (contDiff_const.mul hu),
      fun x => by simp [f,he']⟩
  have hmass : (∫ x, f t x ∂uniform) = 1 := by
    unfold f
    rw [integral_add (integrable_const _) ((intCont _ hp).const_mul _),integral_const_mul,hi]
    simp
  refine ⟨f t,hs,hpos,hmass,?_,(chi_areaLaw hs.cont.measurable
    (fun x => (hpos x).le) hmass).trans he⟩
  intro u hu
  have h := hm u hu
  rw [areaLaw_int hp.measurable hn] at h
  rw [areaLaw_int hs.cont.measurable (fun x => (hpos x).le)]
  simp only [f,add_smul,mul_smul]
  rw [integral_add (intCont uniform ((continuous_const (y := t)).smul (poly_cont hu)))
    (intCont uniform ((continuous_const (y := 1-t)).smul (hp.smul (poly_cont hu)))),integral_smul,integral_smul,h]
  simp only [smul_eq_mul]
  ring

/-- Theorem 6.1, the two smooth density classes. -/
theorem smooth_ranges (N : ℕ) :
    {c | ∃ p : Sphere 3 → ℝ, Smooth p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x, p x ∂uniform) = 1 ∧
      Matches N (areaLaw p) ∧ chi (areaLaw p) = c} = Icc (0:ℝ) 1 ∧
    {c | ∃ p : Sphere 3 → ℝ, Smooth p ∧ (∀ x, 0 < p x) ∧ (∫ x, p x ∂uniform) = 1 ∧
      Matches N (areaLaw p) ∧ chi (areaLaw p) = c} = Ioc (0:ℝ) 1 := by
  constructor
  · ext c
    constructor
    · rintro ⟨p,_,hn,hi,_,rfl⟩
      haveI := areaLaw_prob hn hi
      exact chi_unit _
    · intro h
      rcases h.1.eq_or_lt with he | he
      · rw [← he]; exact smooth_zero N
      obtain ⟨p,hp,hn,hi,hm,hc⟩ := smooth_positive N c ⟨he,h.2⟩
      exact ⟨p,hp,fun x => (hn x).le,hi,hm,hc⟩
  · ext c
    constructor
    · rintro ⟨p,hp,hn,hi,_,rfl⟩
      haveI := areaLaw_prob (fun x => (hn x).le) hi
      exact ⟨chi_positive hp.cont hn hi,(chi_unit _).2⟩
    · exact smooth_positive N c

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

lemma density_blend (X Y T : Measure (Sphere 3)) [IsProbabilityMeasure X]
    [IsProbabilityMeasure Y] [IsFiniteMeasure T] {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    ∀ᵐ x ∂T, density (blend a X Y) T x = a * density X T x + (1-a) * density Y T x := by
  let A := ENNReal.ofReal a • X
  let B := ENNReal.ofReal (1-a) • Y
  haveI : IsFiniteMeasure A := ⟨by simp [A,ENNReal.ofReal_lt_top]⟩
  haveI : IsFiniteMeasure B := ⟨by simp [B,ENNReal.ofReal_lt_top]⟩
  filter_upwards [Measure.rnDeriv_add A B T, Measure.rnDeriv_lt_top A T,
    Measure.rnDeriv_lt_top B T, Measure.rnDeriv_smul_left_of_ne_top X T
      (ENNReal.ofReal_ne_top (r := a)), Measure.rnDeriv_smul_left_of_ne_top Y T
      (ENNReal.ofReal_ne_top (r := 1-a))] with x hx hA hB hu hv
  change ((A+B).rnDeriv T x).toReal = _
  rw [hx, Pi.add_apply, ENNReal.toReal_add hA.ne hB.ne]
  simp only [A,B,hu,hv,Pi.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2),density]

lemma atomic_singular {A : Measure (Sphere 3)} (ha : Atomic A) : uniform ⟂ₘ A := by
  obtain ⟨s,hf,h⟩ := ha
  exact ⟨s,hf.measurableSet,hf.measure_zero _,ae_iff.mp h⟩

lemma chi_uniform_blend {A : Measure (Sphere 3)} [IsProbabilityMeasure A]
    (ha : Atomic A) (hs : A ⟂ₘ reversal A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    chi (blend t uniform A) = t := by
  haveI := blend_prob ht.1 ht.2 uniform A
  have hr : reversal (blend t uniform A) = blend t uniform (reversal A) := by
    rw [reversal,blend,Measure.map_add _ _ continuous_antipode.measurable,
      Measure.map_smul,Measure.map_smul]
    change _ • reversal uniform + _ • reversal A = _
    rw [uniform_reverse,blend]
  let T := uniform + (A + reversal A)
  have hu : uniform ≪ T := Measure.absolutelyContinuous_of_le (by
    intro s; unfold T; rw [Measure.add_apply]; exact le_self_add)
  have hb : A + reversal A ≪ T := Measure.absolutelyContinuous_of_le (by
    intro s; unfold T; rw [Measure.add_apply]; exact le_add_self)
  have hA : A ≪ T := (Measure.absolutelyContinuous_of_le (show A ≤ A + reversal A from
    fun s => by rw [Measure.add_apply]; exact le_self_add)).trans hb
  have hR : reversal A ≪ T := (Measure.absolutelyContinuous_of_le (show reversal A ≤ A + reversal A
    from fun s => by rw [Measure.add_apply]; exact le_add_self)).trans hb
  have hx : blend t uniform A ≪ T := (hu.smul_left _).add_left (hA.smul_left _)
  have hy : reversal (blend t uniform A) ≪ T := by
    rw [hr]; exact (hu.smul_left _).add_left (hR.smul_left _)
  rw [chi_ref _ hx hy,hr]
  have h1 := atomic_singular ha
  have h2 := atomic_singular (reverse_atomic A ha)
  have he : ∀ᵐ x ∂T, (density A T x = 0 ∧ density (reversal A) T x = 0) ∨
      (density uniform T x = 0 ∧ (density A T x = 0 ∨ density (reversal A) T x = 0)) := by
    rw [show ae T = ae (uniform + (A + reversal A)) from rfl, ae_add_measure_iff,
      ae_add_measure_iff]
    refine ⟨?_,?_,?_⟩
    · filter_upwards [Measure.rnDeriv_eq_zero_of_mutuallySingular h1.symm hu,
        Measure.rnDeriv_eq_zero_of_mutuallySingular h2.symm hu] with x hx hy
      left; simp only [Pi.zero_apply] at hx hy; simp [density,hx,hy]
    · filter_upwards [Measure.rnDeriv_eq_zero_of_mutuallySingular h1 hA,
        Measure.rnDeriv_eq_zero_of_mutuallySingular hs.symm hA] with x hx hy
      right; simp only [Pi.zero_apply] at hx hy; simp [density,hx,hy]
    · filter_upwards [Measure.rnDeriv_eq_zero_of_mutuallySingular h2 hR,
        Measure.rnDeriv_eq_zero_of_mutuallySingular hs hR] with x hx hy
      right; simp only [Pi.zero_apply] at hx hy; simp [density,hx,hy]
  calc
    _ = ∫ x, (uniform.rnDeriv T x).toReal • t ∂T := by
      apply integral_congr_ae
      filter_upwards [he,density_blend uniform A T ht,density_blend uniform (reversal A) T ht]
        with x hx h h'
      change _ = density uniform T x * t
      rw [h,h']
      rcases hx with ⟨h₁,h₂⟩ | ⟨h₁,h₂|h₂⟩
      · simp only [h₁,h₂,mul_zero,add_zero,← sq]
        rw [Real.sqrt_sq (mul_nonneg ht.1
          (show 0 ≤ density uniform T x from ENNReal.toReal_nonneg)),mul_comm]
      · simp [h₁,h₂]
      · simp [h₁,h₂]
    _ = t := by rw [integral_rnDeriv_smul hu]; simp


/-- Theorem 6.1, atomic rule and exact interpolation by normalized area. -/
theorem finite_invisibility (N : ℕ) :
    ∃ A : Measure (Sphere 3), IsProbabilityMeasure A ∧ Atomic A ∧ Matches N A ∧
      A ⟂ₘ reversal A ∧ chi A = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
        IsProbabilityMeasure (blend t uniform A) ∧ Matches N (blend t uniform A) ∧
        chi (blend t uniform A) = t := by
  obtain ⟨ι,fi,ni,x,r,hr,hs,h⟩ := choose_caps N
  obtain ⟨a,ha,ht,hc⟩ := balance (fun i => feature N (x i)) (by
    intro l
    obtain ⟨i,hi⟩ := h l
    exact ⟨i,hi _ (by simpa)⟩)
  let A := ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i)
  haveI hp : IsProbabilityMeasure A := by
    constructor
    simp only [A, Measure.finset_sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), ht, ENNReal.ofReal_one]
  have hD : ∀ᵐ y ∂A, y ∈ range x := by
    rw [ae_iff, Measure.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hh : ∀ᵐ y ∂Measure.dirac (x i), y ∈ range x := by
      rw [ae_dirac_eq]; exact mem_range_self i
    rw [Measure.smul_apply, ae_iff.mp hh, smul_zero]
  have hf : Atomic A := ⟨_, finite_range x, hD⟩
  have hm : Matches N A := by
    apply matching
    unfold A
    rw [integral_finset_sum_measure (fun i _ => (intCont (Measure.dirac (x i))
      (feature_cont N)).smul_measure ENNReal.ofReal_ne_top)]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hc
    rw [integral_smul_measure, ENNReal.toReal_ofReal (ha i), integral_dirac]
  have hsing : A ⟂ₘ reversal A := by
    refine ⟨(range x)ᶜ,(finite_range x).measurableSet.compl,ae_iff.mp hD,?_⟩
    apply ae_iff.mp
    filter_upwards [reverse_ae A (finite_range x) hD]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ ⟨j,hj⟩
    have hh := hs j i
    rw [hj,dist_self] at hh
    linarith
  refine ⟨A,hp,hf,hm,hsing,?_,fun t h' => ⟨blend_prob h'.1 h'.2 _ _,?_,
    chi_uniform_blend hf hsing h'⟩⟩
  · simpa [blend] using chi_uniform_blend hf hsing (t := 0) (by simp)
  · intro f hh
    rw [blend_int h'.1 h'.2 _ _ (poly_cont hh),hm f hh]
    ring

end AntipodalAffinity
end
