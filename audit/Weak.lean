import AntipodalAffinity.Stability
import AntipodalAffinity.Deficit
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Topology CompactlySupported
abbrev Laws (d : ℕ) := ProbabilityMeasure (Sphere d)
abbrev law (P : Laws d) : Measure (Sphere d) := (P : Measure (Sphere d))
instance law_prob (P : Laws d) : IsProbabilityMeasure (law P) := P.property

lemma laws_compact : IsCompact (univ : Set (Laws d)) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro U _
  have h (f : C_c(Sphere d, ℝ)) : ∃ r : ℝ,
      Tendsto (fun P : Laws d => ∫ x, f x ∂law P) (U : Filter _) (𝓝 r) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    let F := fun P : Laws d => ∫ x, f x ∂law P
    have hI : (↑(U.map F) : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      apply Eventually.of_forall
      intro P
      have hn := norm_integral_le_of_norm_le_const (μ := law P)
        (f := f) (ae_of_all _ fun x => hC x (mem_univ _))
      rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at hn
      exact abs_le.mp hn
    obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds _ hI
    exact ⟨r, hr⟩
  choose l hl using h
  let L : C_c(Sphere d, ℝ) →ₗ[ℝ] ℝ := {
    toFun := l
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (hl (f+g))
      apply ((hl f).add (hl g)).congr'
      filter_upwards with P
      exact (integral_add (intCont (law P) f.continuous) (intCont (law P) g.continuous)).symm
    map_smul' := by
      intro a f
      apply tendsto_nhds_unique (hl (a • f))
      apply ((hl f).const_mul a).congr'
      filter_upwards with P
      exact (integral_const_mul a f).symm }
  let Λ := PositiveLinearMap.mk₀ L (fun f hf =>
    ge_of_tendsto (hl f) (Eventually.of_forall fun P => integral_nonneg (fun x => (CompactlySupportedContinuousMap.le_def.mp hf) x)))
  let μ := RealRMK.rieszMeasure Λ
  haveI : IsFiniteMeasure μ := by unfold μ RealRMK.rieszMeasure; infer_instance
  have he (f : C_c(Sphere d, ℝ)) : (∫ x, f x ∂μ) = l f := RealRMK.integral_rieszMeasure Λ f
  let one : C_c(Sphere d, ℝ) :=
    ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  have hone : l one = 1 := by
    apply tendsto_nhds_unique (hl one)
    apply tendsto_const_nhds.congr'
    filter_upwards with P
    change 1 = ∫ _ : Sphere d, (1 : ℝ) ∂law P
    simp
  have hp : IsProbabilityMeasure μ := by
    constructor
    have hh := (he one).trans hone
    change (∫ _ : Sphere d, (1 : ℝ) ∂μ) = 1 at hh
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    simpa [measureReal_def] using hh
  let Q : Laws d := ⟨μ, hp⟩
  refine ⟨Q, mem_univ _, ?_⟩
  change Tendsto id (U : Filter _) (𝓝 Q)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C_c(Sphere d, ℝ) := ⟨⟨f, f.continuous⟩, HasCompactSupport.of_compactSpace _⟩
  change Tendsto (fun P : Laws d => ∫ x, g x ∂law P) (U : Filter _) (𝓝 (∫ x, g x ∂μ))
  rw [he]
  exact hl g


def fixed (A : Laws d) := {P : Laws d | Represents (law P) (mean (law A)) (moment (law A))}
def maximizers (A : Laws d) := {P ∈ fixed A | chi (law P) = ceiling (law A)}

lemma weak_int {f : Sphere d → ℝ} (hf : Continuous f) :
    Continuous (fun P : Laws d => ∫ x, f x ∂law P) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

lemma weak_symm {f : Sphere d → ℝ} (hf : Continuous f) :
    Continuous (fun P : Laws d => ∫ x, f x ∂symmMeasure (law P)) := by
  simp_rw [intSymm _ hf]
  exact ((weak_int hf).add (weak_int (hf.comp continuous_antipode))).div_const _

lemma weak_fixed (A : Laws d) : IsClosed (fixed A) := by
  have he : fixed A =
      (⋂ v : Space d, {P : Laws d | (∫ x, proj v x ∂law P) = ⟪v,mean (law A)⟫}) ∩
      (⋂ v : Space d, ⋂ w : Space d, {P : Laws d |
        (∫ x, proj v x * proj w x ∂law P) = ⟪w,moment (law A) v⟫}) := by
    ext P
    simp only [fixed, mem_setOf_eq, represents_iff, mem_inter_iff, mem_iInter]
  rw [he]
  exact IsClosed.inter (isClosed_iInter fun v =>
    isClosed_eq (weak_int (continuous_proj v)) continuous_const)
    (isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (weak_int ((continuous_proj v).mul (continuous_proj w))) continuous_const)

def trial (f : Sphere d → ℝ) (P : Laws d) :=
  2 * ((∫ x, f x ∂law P) - ∫ x, f x ∂symmMeasure (law P)) -
    ∫ x, f x ^ 2 ∂symmMeasure (law P)

lemma trial_gap (P : Laws d) {f : Sphere d → ℝ} (hf : Continuous f) :
    (∫ x, bias (law P) x ^ 2 ∂symmMeasure (law P)) - trial f P =
    ∫ x, (bias (law P) x - f x) ^ 2 ∂symmMeasure (law P) := by
  simp only [sub_sq, mul_assoc]
  rw [integral_add ((intBiasSq _).sub' ((intBiasMul _ hf).const_mul 2))
      (intCont _ (hf.pow 2)), integral_sub (intBiasSq _) ((intBiasMul _ hf).const_mul 2),
      integral_const_mul, bias_integral _ hf]
  unfold trial
  ring

lemma weak_prediction (P : Laws d) {L : Filter (Laws d)} [L.NeBot] (hl : L ≤ 𝓝 P)
    (hc : Tendsto (fun Q => chi (law Q)) L (𝓝 (ceiling (law P)))) :
    ∀ᵐ x ∂symmMeasure (law P), bias (law P) x = proj (q (law P)) x := by
  have h (f : Sphere d → ℝ) (hf : Continuous f) : trial f P ≤ score (law P) := by
    have ht : Continuous (trial f) :=
      (continuous_const.mul ((weak_int hf).sub (weak_symm hf))).sub (weak_symm (hf.pow 2))
    have he : Tendsto (fun Q => 1 - chi (law Q) ^ 2) L (𝓝 (score (law P))) := by
      simpa [ceiling_sq] using (tendsto_const_nhds (x := (1:ℝ))).sub (hc.pow 2)
    apply le_of_tendsto_of_tendsto ((ht.tendsto P).mono_left hl) he
    filter_upwards with Q
    have hg := trial_gap Q hf
    have hz := (exactDeficit (law Q)).2.2
    rw [variance, integral_g_sq, ← chi_eq] at hz
    have hh : 0 ≤ ∫ x, (bias (law Q) x - f x) ^ 2 ∂symmMeasure (law Q) :=
      integral_nonneg fun _ => sq_nonneg _
    linarith
  have he : (∫ x, err (law P) x ∂symmMeasure (law P)) = 0 := by
    apply le_antisymm _ (exactDeficit (law P)).2.1
    by_contra! hp
    have hi : MemLp (bias (law P)) (ENNReal.ofReal 2) (symmMeasure (law P)) :=
      MemLp.of_bound (measurable_bias _).aestronglyMeasurable 1
        (by simpa only [Real.norm_eq_abs] using abs_bias (law P))
    obtain ⟨f,hf,_⟩ := hi.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) (half_pos hp)
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
    linarith [trial_gap P f.continuous, h f f.continuous, error_eq (law P)]
  have hh := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (intErr _)).mp he
  filter_upwards [hh] with x hx using sub_eq_zero.mp (sq_eq_zero_iff.mp hx)


lemma weak_cluster (A P : Laws d) {L : Filter (Laws d)} (hl : ClusterPt P L)
    (hf : ∀ᶠ Q in L, Q ∈ fixed A)
    (hc : Tendsto (fun Q => chi (law Q)) L (𝓝 (ceiling (law A)))) :
    P ∈ maximizers A := by
  let F := 𝓝 P ⊓ L
  haveI : F.NeBot := hl
  have hF : F ≤ L := inf_le_right
  have hP : P ∈ fixed A := (weak_fixed A).mem_of_tendsto
    (show Tendsto id F (𝓝 P) from tendsto_id.mono_left inf_le_left) (hF hf)
  obtain ⟨_,hb,hm⟩ := (show Represents _ _ _ from hP)
  have he : ceiling (law P) = ceiling (law A) := by
    simp only [ceiling, score, q, hb, hm]
  have hc' : Tendsto (fun Q => chi (law Q)) F (𝓝 (ceiling (law P))) :=
    he.symm ▸ hc.mono_left hF
  refine ⟨hP, Eq.trans ((equality_iff _).mpr ?_) he⟩
  have hpred := weak_prediction P (show F ≤ 𝓝 P from inf_le_left) hc'
  suffices hz : (∫ x, sectionError (law P) x ^ 2 ∂symmMeasure (law P)) = 0 by
    have hh := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (intCont (symmMeasure (law P)) (f := fun x => sectionError (law P) x ^ 2)
        (by unfold sectionError; fun_prop))).mp hz
    filter_upwards [hpred,hh] with x h1 h2
    exact ⟨h1, sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  rcases (show 0 ≤ radius (law P) from Real.sqrt_nonneg _).eq_or_lt with hz | hs
  · simp only [sectionError, ← hz, sub_zero, sq_abs, symm_proj_sq, moment_q]
    change score (law P) = 0
    nlinarith [radius_sq (law P)]
  let G := fun Q : Laws d => ∫ x, sectionError (law P) x ^ 2 ∂symmMeasure (law Q)
  have hg : Continuous G := weak_symm (by unfold sectionError; fun_prop)
  let k := factor (law P) * (2 * ceiling (law P))
  have hh : Tendsto (fun Q => k * (ceiling (law P) - chi (law Q))) F (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := k)).mul ((tendsto_const_nhds (x := ceiling (law P))).sub hc')
  apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
  apply le_of_tendsto_of_tendsto ((hg.tendsto P).mono_left (show F ≤ 𝓝 P from inf_le_left)) hh
  filter_upwards [hF hf] with Q hQ
  obtain ⟨_,hb',hm'⟩ := (show Represents _ _ _ from hQ)
  have hq : q (law P) = q (law Q) := by rw [q, q, hb, hb', hm, hm']
  have hs' : score (law P) = score (law Q) := by rw [score, score, hq, hb, hb']
  have hr : radius (law P) = radius (law Q) := by rw [radius, radius, hs']
  have hceil : ceiling (law P) = ceiling (law Q) := by rw [ceiling, ceiling, hs']
  have hfact : factor (law P) = factor (law Q) := by rw [factor, factor, hr, hceil]
  have herr : sectionError (law P) = sectionError (law Q) := by
    funext x; rw [sectionError, sectionError, hr, hq]
  unfold G k
  rw [herr, hfact, hceil, mul_assoc]
  exact sectionSq _ (hr ▸ hs)

/-- Proposition 5.3. Weak limit points, compactness and the uniform
neighborhood assertion for a fixed full moment fiber. -/
theorem weakStability (A : Laws d) :
    (∀ R : ℕ → Laws d, (∀ j, R j ∈ fixed A) →
      Tendsto (fun j => chi (law (R j))) atTop (𝓝 (ceiling (law A))) →
      ∀ P, MapClusterPt P atTop R → P ∈ maximizers A) ∧
    IsCompact (maximizers A) ∧
    ∀ U ∈ 𝓝ˢ (maximizers A), ∃ δ : ℝ, 0 < δ ∧
      ∀ P ∈ fixed A, ceiling (law A) - chi (law P) < δ → P ∈ U := by
  have hseq (R : ℕ → Laws d) (hR : ∀ j, R j ∈ fixed A)
      (h : Tendsto (fun j => chi (law (R j))) atTop (𝓝 (ceiling (law A))))
      (P : Laws d) (hp : MapClusterPt P atTop R) : P ∈ maximizers A := by
    apply weak_cluster A P hp
    · exact eventually_map.mpr (Eventually.of_forall hR)
    · rw [tendsto_map'_iff]; exact h
  refine ⟨hseq, laws_compact.of_isClosed_subset ?_ (subset_univ _), ?_⟩
  · rw [isClosed_iff_clusterPt]
    intro P hp
    apply weak_cluster A P hp
    · exact eventually_principal.mpr fun _ h => h.1
    · exact tendsto_const_nhds.congr' (eventually_principal.mpr fun _ h => h.2.symm)
  · intro U hu
    by_contra! hn
    choose R hR hg hU using fun j : ℕ => hn (1 / ((j:ℝ)+1)) (by positivity)
    have ht : Tendsto (fun j => chi (law (R j))) atTop (𝓝 (ceiling (law A))) := by
      have hh := (tendsto_const_nhds (x := ceiling (law A))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hh
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      · intro j
        change ceiling (law A) - 1 / ((j:ℝ)+1) ≤ _
        linarith [hg j]
      · intro j
        have hQ := hR j
        obtain ⟨_,hb,hm⟩ := (show Represents _ _ _ from hQ)
        apply (upper (law (R j))).trans_eq
        simp only [ceiling, score, q, hb, hm]
    obtain ⟨P,_,hp⟩ := laws_compact.exists_mapClusterPt
      (u := R) (f := atTop) (by simp)
    have hP := hseq R hR ht P hp
    obtain ⟨j,hj⟩ := (hp.frequently (p := fun x => x ∈ U)
      (mem_nhdsSet_iff_forall.mp hu P hP)).exists
    exact hU j hj

end AntipodalAffinity
end
