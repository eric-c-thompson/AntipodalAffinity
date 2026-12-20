import AntipodalAffinity.SmallEnergy
import AntipodalAffinity.Separation

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Metric
open scoped Topology

lemma band_tail (L : ℕ) {p : X → ℝ} {g : X → V} (h : Sobolev p g) :
    eig (L+1) * ‖h.lp.toLp p - (band L).starProjection (h.lp.toLp p)‖^2 ≤ energy g := by
  rw [← energy_norm h.lg]
  apply spectral_bound {i | L < i} (eig_pos (Nat.succ_pos _)) (fun _ hi => eig_mono hi)
  · intro n a hn
    exact (Submodule.mem_orthogonal' (band L) _).mp
      (Submodule.sub_starProjection_mem_orthogonal _) _
      (Submodule.subset_span ⟨n,le_of_not_gt hn,a,rfl⟩)
  · intro n a hn
    rw [inner_sub_left,band_orth hn a (Submodule.starProjection_apply_mem _ _),
      sub_zero,h.mode_pair]

/-- Rellich compactness on the sphere from the finite-dimensional bands. -/
lemma scalar_compact (B : ℝ) (s : Set ScalarL2)
    (hs : ∀ p ∈ s, ‖p‖ ≤ B ∧ ∀ L : ℕ,
      eig (L+1)*‖p - (band L).starProjection p‖^2 ≤ B) : IsCompact (closure s) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (B/(ε/2)^2)
  let C := (band L).subtypeL '' closedBall 0 B
  have hc : IsCompact C := (isCompact_closedBall _ _).image (band L).subtypeL.continuous
  obtain ⟨t,ht,hu⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded _ he
  refine ⟨t,ht,?_⟩
  intro p hp
  let v := (band L).starProjection p
  have hv : v ∈ C := by
    refine ⟨⟨v,(band L).starProjection_apply_mem p⟩,?_,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact ((band L).norm_starProjection_apply_le p).trans (hs p hp).1
  have hdist : dist p v < ε/2 := by
    have hx : (L:ℝ) ≤ eig (L+1) := by unfold eig; push_cast; nlinarith
    have hh := (div_lt_iff₀ (sq_pos_of_pos he)).mp (hL.trans_le hx)
    rw [dist_eq_norm]
    by_contra! h
    exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h 2)
      (eig_pos (Nat.succ_pos L)).le) ((hs p hp).2 L))) hh
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hu hv)
  obtain ⟨hat,had⟩ := mem_iUnion.mp ha
  apply mem_iUnion.mpr
  exact ⟨a,mem_iUnion.mpr ⟨hat,mem_ball.mpr (by
    linarith [dist_triangle p v a,mem_ball.mp had])⟩⟩

abbrev sampleFilter := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

/-- Pointwise compactness of all gradient pairings, then Riesz representation. -/
lemma weak_gradient_limit (g : ℕ → VectorL2) {E : ℝ}
    (ht : Tendsto (fun i => ‖g i‖^2) atTop (𝓝 E))
    (hb : ∀ i, ‖g i‖^2 ≤ ‖g 0‖^2) :
    ∃ G : VectorL2, ‖G‖^2 ≤ E ∧ ∀ v, Tendsto (fun i => ⟪g i,v⟫) sampleFilter (𝓝 ⟪G,v⟫) := by
  let f (i : ℕ) (v : VectorL2) := ⟪g i,v⟫
  let K (v : VectorL2) := closedBall (0:ℝ) (‖g 0‖*‖v‖)
  have hk : IsCompact (univ.pi K) := isCompact_univ_pi fun v => isCompact_closedBall _ _
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hh : univ.pi K ∈ u.map f := by
    change ∀ᶠ i in sampleFilter, f i ∈ univ.pi K
    apply Eventually.of_forall
    intro i v _
    unfold K
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (g i) v).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [hb i,norm_nonneg (g 0)]) (norm_nonneg v))
  obtain ⟨l,hl,h⟩ := hk.ultrafilter_le_nhds' _ hh
  have hx := tendsto_pi_nhds.mp (show Tendsto f sampleFilter (𝓝 l) from h)
  let A : VectorL2 →ₗ[ℝ] ℝ := {
    toFun := l
    map_add' := fun v w => tendsto_nhds_unique (hx (v+w))
      (by simpa only [f,inner_add_right] using (hx v).add (hx w))
    map_smul' := fun r v => tendsto_nhds_unique (hx (r • v))
      (by simpa only [f,real_inner_smul_right,RingHom.id_apply,smul_eq_mul] using (hx v).const_mul r) }
  have ha (v) : ‖A v‖ ≤ ‖g 0‖*‖v‖ := by
    simpa [K,A] using (hl v (mem_univ v))
  let G := (InnerProductSpace.toDual ℝ VectorL2).symm (A.mkContinuous _ ha)
  have hg (v) : Tendsto (fun i => ⟪g i,v⟫) sampleFilter (𝓝 ⟪G,v⟫) := by
    unfold G
    rw [InnerProductSpace.toDual_symm_apply]
    exact hx v
  refine ⟨G,?_,hg⟩
  have hn : Tendsto (fun i => ‖g i‖^2) sampleFilter (𝓝 E) :=
    ht.mono_left (Ultrafilter.of_le _)
  have h0 := le_of_tendsto_of_tendsto ((hg G).const_mul 2)
    (hn.add_const (‖G‖^2)) (Eventually.of_forall fun i => by
      have := sq_nonneg ‖g i-G‖
      rw [norm_sub_sq_real] at this; linarith)
  rw [real_inner_self_eq_norm_sq] at h0; linarith

lemma sobolev_limit {p : ℕ → X → ℝ} {g : ℕ → X → V} (h : ∀ i, Sobolev (p i) (g i))
    {P : ScalarL2} {G : VectorL2}
    (hp : Tendsto (fun i => (h i).lp.toLp _) atTop (𝓝 P))
    (hg : ∀ v, Tendsto (fun i => ⟪(h i).lg.toLp _,v⟫) sampleFilter (𝓝 ⟪G,v⟫)) :
    Sobolev P G := by
  have t (u : X → V) (hu : MemLp u 2 uniform) :
      Tendsto (fun i => ∫ x, ⟪g i x,u x⟫ ∂uniform) sampleFilter
        (𝓝 (∫ x, ⟪G x,u x⟫ ∂uniform)) := by
    have hh := hg (hu.toLp _)
    rw [← Lp.toLp_coeFn G (Lp.memLp G)] at hh
    simpa only [pair_L2] using hh
  refine ⟨Lp.memLp P,Lp.memLp G,?_,?_⟩
  · let r (x : X) := ⟪G x,x.val⟫
    have hr : MemLp r 2 uniform := by
      apply (Lp.memLp G).mono ((Lp.aestronglyMeasurable G).inner
        continuous_subtype_val.aestronglyMeasurable)
      exact Eventually.of_forall fun x => by simpa [r] using abs_real_inner_le_norm (G x) x.val
    have hu : MemLp (fun x => r x • x.val) 2 uniform := by
      apply hr.mono (hr.1.smul continuous_subtype_val.aestronglyMeasurable)
      exact Eventually.of_forall fun x => by simp [norm_smul]
    have hi := t _ hu
    have hz : (∫ x, r x^2 ∂uniform) = 0 := by
      have he (x : X) : ⟪G x,r x • x.val⟫ = r x^2 := by simp [real_inner_smul_right,r,sq]
      simp_rw [he] at hi
      refine tendsto_nhds_unique_of_eventuallyEq hi tendsto_const_nhds ?_
      refine Eventually.of_forall fun i => integral_eq_zero_of_ae ?_
      filter_upwards [(h i).tan] with x hx
      simp [real_inner_smul_right,hx]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (sq_int hr)).mp hz]
      with x hx
    exact sq_eq_zero_iff.mp hx
  intro v φ hφ
  let F x := 2*proj v x*φ x.val - fderiv ℝ φ x.val (tangent v x)
  have hc : Continuous (fun x : X => fderiv ℝ φ x.val (tangent v x)) :=
    ((hφ.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply (tangent_cont _)
  have hφ' := hφ.continuous
  have hF := lpCont (show Continuous F by unfold F; fun_prop)
  have ht := (hp.mono_left (Ultrafilter.of_le _)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := hF.toLp _))
  rw [← Lp.toLp_coeFn P (Lp.memLp P)] at ht
  simp only [pair_real] at ht
  have hh := t (fun x => φ x.val • v) (lpCont (by fun_prop))
  simp only [real_inner_smul_right,mul_comm (φ _)] at hh
  exact tendsto_nhds_unique_of_eventuallyEq hh ht
    (Eventually.of_forall fun i => (h i).weak v φ hφ)

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped Topology

private lemma sep_rep {N : ℕ} {e : ℝ} (he : e ∈ sepSet N) :
    ∃ p g, Admissible N p g ∧ Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      chi (areaLaw p) = 0 ∧ energy g = e := by
  obtain ⟨p,g,h,hs,rfl⟩ := he
  obtain ⟨q,hm,hn,he,hq,ha⟩ := density_rep h.sob h.nn
  exact ⟨q,g,⟨hq,Eventually.of_forall hn,(integral_congr_ae he.symm).trans h.mass,
    ha ▸ h.matchU⟩,hm,hn,ha ▸ hs,rfl⟩

private lemma norm_bound {N : ℕ} {p : X → ℝ} {g : X → V} (h : Admissible N p g)
    (hm : Measurable p) (hn : ∀ x, 0 ≤ p x) :
    ‖h.sob.lp.toLp _‖ ≤ energy g + 2 := by
  have ha := h.sob.lp
  have hb := (spectral_gaps N h.sob hm hn h.matchU).1
  have hh : 1 ≤ eig (N+1) := by unfold eig; push_cast; nlinarith
  have he : 0 ≤ energy g := by rw [← energy_norm h.sob.lg]; positivity
  have hi := hb.trans (div_le_self he hh)
  have h1 : (∫ x, p x^2 ∂uniform) = (∫ x, (p x-1)^2 ∂uniform) + 1 := by
    have hj := ha.integrable (by norm_num)
    simp_rw [show ∀ x, (p x-1)^2 = p x^2-2*p x+1 by intro; ring]
    rw [integral_add (show Integrable (fun x => p x^2-2*p x) uniform from (sq_int ha).sub (hj.const_mul 2)) (integrable_const _),
      integral_sub (sq_int ha) (hj.const_mul _),integral_const_mul,h.mass]; simp; ring
  nlinarith [square_norm ha,sq_nonneg (‖ha.toLp _‖-1)]

private lemma sep_limit {N : ℕ} {p : ℕ → X → ℝ} {g : ℕ → X → V}
    (h : ∀ i, Admissible N (p i) (g i)) (hm : ∀ i, Measurable (p i))
    (hn : ∀ i x, 0 ≤ p i x) (hs : ∀ i, chi (areaLaw (p i)) = 0)
    {P : ScalarL2} {G : VectorL2} (hw : Sobolev P G)
    (ht : Tendsto (fun i => (h i).sob.lp.toLp _) atTop (𝓝 P)) :
    energy G ∈ sepSet N := by
  obtain ⟨r,_,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hl : ∀ᵐ x ∂uniform, Tendsto (fun i => p (r i) x) atTop (𝓝 (P x)) := by
    filter_upwards [hlim,ae_all_iff.mpr (fun i => (h i).sob.lp.coeFn_toLp)] with x h1 h2
    simpa only [h2] using h1
  have hp : ∀ᵐ x ∂uniform, 0 ≤ P x :=
    hl.mono fun x hx => ge_of_tendsto' hx (fun i => hn _ _)
  obtain ⟨q,hqm,hqn,he,hq,_⟩ := density_rep hw hp
  have ht' (f : X → ℝ) (hf : Continuous f) :
      Tendsto (fun i => ∫ x, p i x * f x ∂uniform) atTop
        (𝓝 (∫ x, q x * f x ∂uniform)) := by
    have h' := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (lpCont hf).toLp _))
    have hh : hq.lp.toLp q = P := Lp.ext (hq.lp.coeFn_toLp.trans he.symm)
    rw [← hh] at h'
    simpa only [pair_real] using h'
  have hmass : (∫ x, q x ∂uniform) = 1 := by
    have hh := ht' _ (continuous_const (y := (1:ℝ)))
    simp only [mul_one] at hh
    exact tendsto_nhds_unique_of_eventuallyEq hh tendsto_const_nhds
      (Eventually.of_forall fun i => (h i).mass)
  refine ⟨q,G,⟨hq,Eventually.of_forall hqn,hmass,?_⟩,?_,rfl⟩
  · intro f hf
    rw [areaLaw_int hqm hqn]
    refine tendsto_nhds_unique_of_eventuallyEq (ht' f (poly_cont hf)) tendsto_const_nhds
      (Eventually.of_forall fun i => ?_)
    have heq := (h i).matchU f hf
    rw [areaLaw_int (hm i) (hn i)] at heq
    exact heq
  · have hr : ∀ᵐ x ∂uniform, Tendsto (fun i => p (r i) x) atTop (𝓝 (q x)) := by
      filter_upwards [hl,he] with x h1 h2
      rw [← h2]; exact h1
    have hr' : ∀ᵐ x ∂uniform, Tendsto (fun i => p (r i) (antipode x)) atTop
        (𝓝 (q (antipode x))) := by
      refine ae_of_ae_map (p := fun y => Tendsto (fun i => p (r i) y) atTop (𝓝 (q y)))
        continuous_antipode.measurable.aemeasurable ?_
      rw [← reversal,uniform_reverse]; exact hr
    rw [chi_areaLaw hqm hqn hmass]
    apply integral_eq_zero_of_ae
    filter_upwards [hr,hr',ae_all_iff.mpr (fun i =>
      zero_product (h i).sob.lp (hm i) (hn i) (h i).mass (hs i))] with x h1 h2 h3
    have hz := tendsto_nhds_unique_of_eventuallyEq (h1.mul h2)
      (tendsto_const_nhds (x := (0:ℝ))) (Eventually.of_forall fun i => mul_eq_zero.mpr (h3 (r i)))
    simp [hz]


/-- The unnumbered minimum claim after Theorem 9.6. -/
theorem attainment (N : ℕ) : sepEnergy N ∈ sepSet N := by
  have hb : BddBelow (sepSet N) := by
    refine ⟨0,?_⟩
    rintro E ⟨p,g,h,_,rfl⟩
    rw [← energy_norm h.sob.lg]; positivity
  obtain ⟨e,he,ht,hm⟩ := exists_seq_tendsto_sInf (sep_nonempty N) hb
  choose p g h hp hn hs hg using fun i => sep_rep (hm i)
  let f i := (h i).sob.lp.toLp _
  have hc : IsCompact (closure (range f)) := by
    apply scalar_compact (e 0+2)
    rintro _ ⟨i,rfl⟩
    constructor
    · exact (norm_bound (h i) (hp i) (hn i)).trans
        (add_le_add_right ((hg i).trans_le (he (Nat.zero_le i))) _)
    intro L
    exact (band_tail L (h i).sob).trans (by rw [hg]; linarith [he (Nat.zero_le i)])
  obtain ⟨P,_,r,hr,hP⟩ := hc.tendsto_subseq (x := f) fun i => subset_closure (mem_range_self _)
  let u i := (h (r i)).sob.lg.toLp _
  have hu i : ‖u i‖^2 = e (r i) := (energy_norm _).trans (hg _)
  obtain ⟨G,hG,hw⟩ := weak_gradient_limit u (E := sepEnergy N)
    (by simp_rw [hu]; exact ht.comp hr.tendsto_atTop)
    (fun i => by rw [hu,hu]; exact he (hr.monotone (Nat.zero_le _)))
  have hh := sobolev_limit (fun i => (h (r i)).sob) (P := P) (G := G) hP hw
  have hm' := sep_limit (fun i => h (r i)) (fun i => hp (r i)) (fun i => hn (r i))
    (fun i => hs (r i)) hh hP
  have hi : energy G = sepEnergy N := by
    apply le_antisymm _ (csInf_le hb hm')
    rw [← energy_norm (Lp.memLp G),Lp.toLp_coeFn]
    exact hG
  exact hi ▸ hm'


private lemma binary_values {p : X → ℝ} (hp : MemLp p 2 uniform)
    (hn : ∀ x, 0 ≤ p x) (hi : (∫ x, p x ∂uniform) = 1)
    (hs : ∀ᵐ x ∂uniform, p x = 0 ∨ p (antipode x) = 0)
    (hu : (∫ x, oddPart p x^2 ∂uniform) ≤ 1) :
    ∀ᵐ x ∂uniform, p x = 0 ∨ p x = 2 := by

  have hq : MemLp (fun x => p (antipode x)) 2 uniform := hp.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  have he : (∫ x, |oddPart p x| ∂uniform) = 1 := by
    have hh : (fun x => |oddPart p x|) =ᵐ[uniform] fun x => (p x + p (antipode x))/2 := by
      filter_upwards [hs] with x hx
      rcases hx with h|h <;> simp [oddPart,h,abs_div,abs_of_nonneg (hn _)]
    rw [integral_congr_ae hh,integral_div,integral_add (hp.integrable (by norm_num))
      (hq.integrable (by norm_num)),reversal_integral,hi]; norm_num
  have ha := ((odd_lp hp).integrable (by norm_num)).abs
  have hb : Integrable (fun x => oddPart p x ^ 2 + 1 - 2*|oddPart p x|) uniform :=
    ((sq_int (odd_lp hp)).add (integrable_const 1)).sub (ha.const_mul 2)
  have hc (x) : 0 ≤ oddPart p x ^ 2 + 1 - 2*|oddPart p x| := by
    nlinarith [sq_abs (oddPart p x),sq_nonneg (|oddPart p x|-1)]
  have hz : (∫ x, oddPart p x ^ 2 + 1 - 2*|oddPart p x| ∂uniform) = 0 := by
    apply le_antisymm _ (integral_nonneg hc)
    rw [integral_sub (show Integrable (fun x => oddPart p x^2+1) uniform from
      (sq_int (odd_lp hp)).add (integrable_const 1)) (ha.const_mul _),
      integral_add (sq_int (odd_lp hp)) (integrable_const 1),integral_const_mul,he]
    simp; linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg hc hb).mp hz,hs] with x hx h
  rcases h with h|h
  · exact Or.inl h
  · right
    change oddPart p x^2 + 1 - 2*|oddPart p x| = 0 at hx
    simp [oddPart,h,abs_div,abs_of_nonneg (hn x)] at hx
    nlinarith [sq_nonneg (p x-2)]

/-- A smooth scalar function fixing 0 and 2 whose derivative vanishes
at both. Its composition with a two-valued function has zero weak field. -/
private lemma binary_field {p : X → ℝ} {g : X → V} (h : Sobolev p g)
    (hp : ∀ᵐ x ∂uniform, p x = 0 ∨ p x = 2) (n) (a : X) :
    (0:ℝ) = eig n * ⟪h.lp.toLp _,Y n a⟫ := by
  let D (t : ℝ) := t^2+(t-2)^2
  let b (t : ℝ) := 2*t / D t
  let c (t : ℝ) := 8*t*(2-t) / (D t)^2
  have hd (t) : 2 ≤ D t := by unfold D; nlinarith [sq_nonneg (t-1)]
  have hz (t) : 0 < D t := by linarith [hd t]
  have hD : Continuous D := by unfold D; fun_prop
  have hb : Continuous b := Continuous.div (by fun_prop) hD fun t => (hz t).ne'
  have hc : Continuous c := Continuous.div (by fun_prop) (hD.pow _) fun t => by
    exact pow_ne_zero _ (hz t).ne'
  have hb' (t) : |b t| ≤ 2 := by
    unfold b
    rw [abs_div,abs_of_pos (hz t),div_le_iff₀ (hz t),abs_le]
    unfold D; constructor <;> nlinarith [sq_nonneg (t-1),sq_nonneg (2*t-3)]
  have hc' (t) : |c t| ≤ 2 := by
    unfold c
    rw [abs_div,abs_of_pos (sq_pos_of_pos (hz t)),div_le_iff₀ (sq_pos_of_pos (hz t)),abs_le]
    have h1 : 2 * D t ≤ D t^2 := by nlinarith [hd t]
    unfold D at *
    constructor <;> nlinarith [sq_nonneg (t-1)]
  have hder (t) : HasDerivAt (fun s => b s*s) (c t) t := by
    have hD' : HasDerivAt D (2*t+2*(t-2)) t := by
      convert ((hasDerivAt_id' t).pow 2).add (((hasDerivAt_id' t).sub_const 2).pow 2) using 1
      norm_num
    convert ((((hasDerivAt_id' t).const_mul 2).div hD' (hz t).ne').mul (hasDerivAt_id' t)) using 1
    simp only [c,Pi.div_apply]
    field_simp
    unfold D; ring
  obtain ⟨w,hw,h1,_⟩ := graph_approx h
  have hw' : WithLp.toLp 2 (h.lp.toLp p,w.ofLp.2) ∈ smoothGraph.topologicalClosure := by
    rw [← h1]; exact hw
  have hh := weighted_identity h.lp _ hw' b c hb hc hb' hc' hder n a
  nth_rw 1 [← Lp.toLp_coeFn w.ofLp.2 (Lp.memLp _)] at hh
  rw [pair_L2,pair_real] at hh
  rw [Y,pair_real]
  convert hh using 1
  · symm; apply integral_eq_zero_of_ae
    filter_upwards [hp] with x hx
    rcases hx with hx|hx <;> norm_num [hx,c,D]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rcases hx with hx|hx <;> norm_num [hx,b,D]


/-- Strictness for each fixed degree. -/
theorem strict_separation (N : ℕ) : 2*lambdaStar N < sepEnergy N := by
  obtain ⟨p,g,h,hm,hn,hs,hg⟩ := sep_rep (attainment N)
  obtain ⟨u,hu,hz,hb,hE⟩ := local_field h.sob hm
  have hi := sep_estimate h.sob.lp hm hn h.mass h.matchU hs hu hz hE
  have ha := zero_product h.sob.lp hm hn h.mass hs
  have hk := odd_lower h.sob.lp hn h.mass ha
  have hl : 0 < 2*lambdaStar N := mul_pos (by norm_num) (star_pos _)
  by_contra! hf
  have ho : (∫ x, oddPart p x^2 ∂uniform) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hl
    rw [mul_one]; exact hi.trans (hb.trans (hg.trans_le hf))
  have hp := binary_values h.sob.lp hn h.mass ha ho
  have h0 : MemLp (0 : X → V) 2 uniform := MemLp.zero
  have he := sep_estimate h.sob.lp hm hn h.mass h.matchU hs h0
    (Eventually.of_forall fun _ _ => rfl) (by
      intro n a
      rw [MemLp.toLp_zero,inner_zero_left]; exact binary_field h.sob hp n a)
  rw [← energy_norm h0,MemLp.toLp_zero,norm_zero] at he
  nlinarith

end AntipodalAffinity
end
