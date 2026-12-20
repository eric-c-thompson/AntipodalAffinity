import AntipodalAffinity.SmallEnergy
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

/-- Exact antipodal separation at prescribed polynomial order. -/
def sepSet (N : ℕ) := {E | ∃ p g, Admissible N p g ∧ chi (areaLaw p) = 0 ∧ energy g = E}
def sepEnergy (N : ℕ) := sInf (sepSet N)

lemma zero_product {p : X → ℝ} (hLp : MemLp p 2 uniform) (hm : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (hi : (∫ x, p x ∂uniform) = 1) (hs : chi (areaLaw p) = 0) :
    ∀ᵐ x ∂uniform, p x = 0 ∨ p (antipode x) = 0 := by
  rw [chi_areaLaw hm hn hi] at hs
  have hp := hLp.integrable (by norm_num)
  have hq : MemLp (fun x => p (antipode x)) 2 uniform := hLp.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  have h : Integrable (fun x => Real.sqrt (p x * p (antipode x))) uniform := by
    apply (hp.add (hq.integrable (by norm_num))).mono' (hm.mul (hm.comp continuous_antipode.measurable)).sqrt.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply,Function.comp_apply]
      apply (Real.sqrt_le_left (add_nonneg (hn _) (hn _))).mpr
      nlinarith [mul_nonneg (hn x) (hn (antipode x)),sq_nonneg (p x),sq_nonneg (p (antipode x))]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => Real.sqrt_nonneg _) h).mp hs]
    with x hx
  exact mul_eq_zero.mp ((Real.sqrt_eq_zero (mul_nonneg (hn _) (hn _))).mp hx)

lemma odd_lower {p : X → ℝ} (hp : MemLp p 2 uniform)
    (hn : ∀ x, 0 ≤ p x) (hi : (∫ x, p x ∂uniform) = 1)
    (hs : ∀ᵐ x ∂uniform, p x = 0 ∨ p (antipode x) = 0) :
    1 ≤ ∫ x, oddPart p x ^ 2 ∂uniform := by
  have ho := odd_lp hp
  have hq : MemLp (fun x => p (antipode x)) 2 uniform := hp.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  have he : (∫ x, |oddPart p x| ∂uniform) = 1 := by
    have hh : (fun x => |oddPart p x|) =ᵐ[uniform] fun x => (p x + p (antipode x))/2 := by
      filter_upwards [hs] with x hx
      rcases hx with h|h <;> simp [oddPart,h,abs_div,abs_of_nonneg (hn _)]
    rw [integral_congr_ae hh,integral_div,integral_add (hp.integrable (by norm_num))
      (hq.integrable (by norm_num)),reversal_integral,hi]; norm_num
  have h (x) : 2*|oddPart p x| ≤ oddPart p x^2 + 1 := by
    nlinarith [sq_abs (oddPart p x),sq_nonneg (|oddPart p x|-1)]
  have ha := (ho.integrable (by norm_num)).abs
  have hb := integral_mono (ha.const_mul 2) ((sq_int ho).add (integrable_const 1)) h
  simp only [Pi.add_apply, integral_const_mul, integral_add (sq_int ho) (integrable_const 1),
    he,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hb
  linarith

lemma modeGrad_reverse (n : ℕ) (a x : X) (hn : Odd n) :
    modeGrad n a (antipode x) = modeGrad n a x := by
  simp [modeGrad,tangent,(leg_parity n _).2,hn.neg_one_pow]


lemma sep_estimate {N : ℕ} {p : X → ℝ} (hp : MemLp p 2 uniform)
    (hm : Measurable p) (hn : ∀ x, 0 ≤ p x) (hi : (∫ x, p x ∂uniform) = 1)
    (ht : Matches N (areaLaw p)) (hs : chi (areaLaw p) = 0)
    {u : X → V} (hu : MemLp u 2 uniform) (hz : ∀ᵐ x ∂uniform, p x = 0 → u x = 0)
    (he : ∀ n a, ⟪hu.toLp u,DY n a⟫ = eig n * ⟪hp.toLp p,Y n a⟫) :
    2*lambdaStar N * (∫ x, oddPart p x ^ 2 ∂uniform) ≤ energy u := by
  let r x := u (antipode x)
  have hr : MemLp r 2 uniform := hu.comp_measurePreserving
    (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩)
  have hz' : ∀ᵐ x ∂uniform, p (antipode x) = 0 → u (antipode x) = 0 := by
    refine ae_of_ae_map (p := fun y => p y = 0 → u y = 0)
      continuous_antipode.measurable.aemeasurable ?_
    rw [← reversal,uniform_reverse]; exact hz
  have hperp : ⟪hu.toLp _,hr.toLp _⟫ = 0 := by
    rw [pair_L2]
    apply integral_eq_zero_of_ae
    filter_upwards [hz,hz',zero_product hp hm hn hi hs] with x h1 h2 h3
    rcases h3 with hx|hx
    · simp [h1 hx]
    · simp [r,h2 hx]
  have hnorm : ‖hr.toLp _‖^2 = energy u := by
    rw [energy_norm]; exact reversal_integral (fun x => ‖u x‖^2)
  have hm' (n) (a) (ho : Odd n) : ⟪hr.toLp _,DY n a⟫ = ⟪hu.toLp _,DY n a⟫ := by
    rw [DY,pair_L2,pair_L2,← reversal_integral (fun x => ⟪r x,modeGrad n a x⟫)]
    simp [modeGrad_reverse _ _ _ ho,r]
  let v := (1/2:ℝ) • (hu.toLp _ + hr.toLp _)
  have h := spectral_bound {i | N < i ∧ Odd i} (star_pos N)
    (fun i hi => eig_mono ((nextOdd_spec N).2.2 i hi.1 hi.2))
    ((odd_lp hp).toLp _) v (by
      intro i a hh
      rw [odd_inner hp]
      by_cases ho : Odd i
      · have hi' : i ≤ N := le_of_not_gt fun h' => hh ⟨h',ho⟩
        have him : 0 < i := by rw [Nat.odd_iff] at ho; omega
        have hx := ht _ (uni_proj a (uni_mono hi' (uni_leg i)))
        rw [areaLaw_int hm hn] at hx
        rw [Y,pair_real,show (∫ x, p x * mode i a x ∂uniform) = 0 from
          hx.trans (mode_mean him a),mul_zero]
      · simp [(Nat.not_odd_iff_even.mp ho).neg_one_pow]) (by
      intro i a hh
      rw [odd_inner hp,hh.2.neg_one_pow]
      unfold v
      rw [real_inner_smul_left,inner_add_left,hm' i a hh.2,he]; ring)
  unfold v at h
  rw [square_norm,norm_smul,mul_pow,norm_add_sq_real,hperp,hnorm,energy_norm] at h
  norm_num at h
  linarith

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

abbrev GraphSpace := WithLp 2 (ScalarL2 × VectorL2)

def Tangential (F : V → ℝ) (G : X → V) :=
  ∀ (x : X) v, ⟪G x,v⟫ = fderiv ℝ F x.val (tangent v x)

def SmoothPair (y : GraphSpace) := ∃ (F : V → ℝ) (G : X → V)
    (hf : ContDiff ℝ 1 F) (hg : Continuous G) (_ : Tangential F G),
    y.ofLp.1 = (lpCont (hf.continuous.comp continuous_subtype_val)).toLp _ ∧
    y.ofLp.2 = (lpCont hg).toLp _

def smoothGraph : Submodule ℝ GraphSpace where
  carrier := {y | SmoothPair y}
  zero_mem' := by
    refine ⟨0,0,contDiff_const,continuous_const,?_,(MemLp.toLp_zero _).symm,
      (MemLp.toLp_zero _).symm⟩
    intro x v
    simp
  add_mem' := by
    rintro y z ⟨F,G,hf,hg,h,y1,y2⟩ ⟨A,B,ha,hb,k,z1,z2⟩
    refine ⟨F+A,G+B,hf.add ha,hg.add hb,?_,?_,?_⟩
    · intro x v
      rw [fderiv_add (hf.differentiable le_rfl _) (ha.differentiable le_rfl _),
        Pi.add_apply,inner_add_left,h x v,k x v,ContinuousLinearMap.add_apply]
    · rw [WithLp.ofLp_add,Prod.fst_add,y1,z1,← MemLp.toLp_add]; rfl
    · rw [WithLp.ofLp_add,Prod.snd_add,y2,z2,← MemLp.toLp_add]
  smul_mem' := by
    rintro r y ⟨F,G,hf,hg,h,y1,y2⟩
    refine ⟨fun x => r * F x,r • G,contDiff_const.mul hf,hg.const_smul r,?_,?_,?_⟩
    · intro x v
      rw [fderiv_const_mul (hf.differentiable le_rfl _),Pi.smul_apply,real_inner_smul_left,
        h x v,ContinuousLinearMap.smul_apply,smul_eq_mul]
    · rw [WithLp.ofLp_smul,Prod.smul_fst,y1,← MemLp.toLp_const_smul]; rfl
    · rw [WithLp.ofLp_smul,Prod.smul_snd,y2,← MemLp.toLp_const_smul]

lemma mode_in_graph (n) (a : X) : WithLp.toLp 2 (Y n a,DY n a) ∈ smoothGraph := by
  let l := innerSL ℝ a.val
  refine ⟨leg n ∘ l,modeGrad n a,(leg_smooth n).1.comp l.contDiff,modeGrad_cont n a,?_,rfl,rfl⟩
  intro x v
  have h := ((leg_diff n (l x.val)).1.comp_hasFDerivAt x.val l.hasFDerivAt).fderiv
  rw [h,ContinuousLinearMap.smul_apply,smul_eq_mul,modeGrad,real_inner_smul_left]
  change _ = slope n (proj a.val x) * ⟪a.val,tangent v x⟫
  rw [tangent,tangent,inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    real_inner_comm v x.val]
  unfold proj; ring

lemma graph_identity (y : GraphSpace) (hy : y ∈ smoothGraph.topologicalClosure) (n) (a : X) :
    ⟪y.ofLp.2,DY n a⟫ = eig n * ⟪y.ofLp.1,Y n a⟫ := by
  have hc := WithLp.prod_continuous_ofLp 2 ScalarL2 VectorL2
  apply closure_minimal (s := (smoothGraph : Set GraphSpace))
    (t := {w | ⟪w.ofLp.2,DY n a⟫ = eig n * ⟪w.ofLp.1,Y n a⟫}) ?_
    (isClosed_eq (hc.snd.inner continuous_const)
      (continuous_const.mul (hc.fst.inner continuous_const))) hy
  rintro w ⟨F,G,hf,hg,h,w1,w2⟩
  simp only [mem_setOf_eq,w1,w2]
  exact (sobolev_of_extension hf hg h).mode_pair n a


/-- The scalar coordinate is fixed by orthogonal projection onto the closed
graph. The vector coordinate can only decrease in norm. -/
lemma graph_approx {p : X → ℝ} {g : X → V} (h : Sobolev p g) :
    ∃ w : GraphSpace, w ∈ smoothGraph.topologicalClosure ∧
      w.ofLp.1 = h.lp.toLp p ∧ ‖w.ofLp.2‖ ^ 2 ≤ energy g := by
  let K := smoothGraph.topologicalClosure
  letI : IsClosed (K : Set GraphSpace) := smoothGraph.isClosed_topologicalClosure
  let z : GraphSpace := WithLp.toLp 2 (h.lp.toLp p,h.lg.toLp g)
  let w := K.starProjection z
  have hw : w ∈ K := K.starProjection_apply_mem z
  have he (n : ℕ) (a : X) : ⟪z.ofLp.1-w.ofLp.1,Y n a⟫ = 0 := by
    have hm : WithLp.toLp 2 (Y n a,DY n a) ∈ K := subset_closure (mode_in_graph n a)
    have ho := (Submodule.mem_orthogonal' K (z-w)).mp
      (Submodule.sub_starProjection_mem_orthogonal z) _ hm
    rw [WithLp.prod_inner_apply,WithLp.ofLp_sub,WithLp.ofLp_toLp 2 (Y n a,DY n a),Prod.fst_sub,Prod.snd_sub,
      inner_sub_left,inner_sub_left,graph_identity w hw] at ho
    have hh : ⟪z.ofLp.2,DY n a⟫ = eig n * ⟪z.ofLp.1,Y n a⟫ := h.mode_pair n a
    rw [hh] at ho
    have hn : 0 < 1 + eig n := by unfold eig; positivity
    apply (mul_eq_zero.mp (show (1+eig n)*⟪z.ofLp.1-w.ofLp.1,Y n a⟫ = 0 by
      rw [inner_sub_left]; linarith)).resolve_left hn.ne'
  have hi := spectral_bound ∅ (show (0:ℝ) < 1 by norm_num) (by simp)
    (z.ofLp.1-w.ofLp.1) 0 (fun n a _ => he n a) (by simp)
  have heq : w.ofLp.1 = z.ofLp.1 := by
    simp only [one_mul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at hi
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z.ofLp.1-w.ofLp.1)]))).symm
  refine ⟨w,hw,heq,?_⟩
  have hn := pow_le_pow_left₀ (norm_nonneg w) (K.norm_starProjection_apply_le z) 2
  change ‖w‖^2 ≤ ‖z‖^2 at hn
  simp only [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply,heq] at hn
  rw [← energy_norm h.lg,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact (add_le_add_iff_left _).mp hn

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped Topology

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma mul_test {b : X → ℝ} {f : X → E} (hf : MemLp f 2 uniform)
    (hm : AEStronglyMeasurable b uniform) (hb : ∀ x, |b x| ≤ 2) :
    MemLp (fun x => b x • f x) 2 uniform := by
  apply (hf.const_smul (2:ℝ)).mono (hm.smul hf.1)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

lemma test_limit {b : ℕ → X → ℝ} {c : X → ℝ} {f : X → E}
    (hf : MemLp f 2 uniform)
    (hm : ∀ i, AEStronglyMeasurable (b i) uniform) (hb : ∀ i x, |b i x| ≤ 2)
    (hn : AEStronglyMeasurable c uniform) (hc : ∀ x, |c x| ≤ 2)
    (h : ∀ᵐ x ∂uniform, Tendsto (fun i => b i x) atTop (𝓝 (c x))) :
    Tendsto (fun i => (mul_test hf (hm i) (hb i)).toLp _) atTop
      (𝓝 ((mul_test hf hn hc).toLp _)) := by
  let D (i : ℕ) (x : X) := b i x • f x - c x • f x
  have hD (i) : MemLp (D i) 2 uniform :=
    (mul_test hf (hm i) (hb i)).sub (mul_test hf hn hc)
  have ht : Tendsto (fun i => ∫ x, ‖D i x‖^2 ∂uniform) atTop
      (𝓝 (∫ _ : X, (0:ℝ) ∂uniform)) := by
    have hi : Integrable (fun x => ‖f x‖^2) uniform :=
      MemLp.integrable_norm_pow' (p := 2) (by simpa using hf)
    apply tendsto_integral_of_dominated_convergence (fun x => 16 * ‖f x‖^2)
      (fun i => (hD i).1.norm.pow _) (hi.const_mul _)
    · intro i
      refine Eventually.of_forall fun x => ?_
      have hd : ‖D i x‖ ≤ 4 * ‖f x‖ := by
        unfold D
        rw [← sub_smul,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (b i x) (c x),hb i x,hc x]) (norm_nonneg _)
      rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
    · filter_upwards [h] with x hx
      simpa [D] using (((hx.smul (tendsto_const_nhds (x := f x))).sub
        (tendsto_const_nhds (x := c x • f x))).norm.pow 2)
  have he (i) : (∫ x, ‖D i x‖^2 ∂uniform) = ‖(mul_test hf (hm i) (hb i)).toLp _ -
      (mul_test hf hn hc).toLp _‖ ^ 2 := by
    rw [← MemLp.toLp_sub,← real_inner_self_eq_norm_sq,pair_L2]
    simp only [real_inner_self_eq_norm_sq,Pi.sub_apply,D]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [he,integral_zero,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using ht.sqrt
end

/-- Composition in the weak eigenvalue identity. Both multipliers are bounded,
so no derivative of a weak function is used as a test function. -/
lemma weighted_identity {p : X → ℝ} (hp : MemLp p 2 uniform)
    (G : VectorL2) (hw : WithLp.toLp 2 (hp.toLp p,G) ∈ smoothGraph.topologicalClosure)
    (b c : ℝ → ℝ) (hb : Continuous b) (hc : Continuous c)
    (hb' : ∀ t, |b t| ≤ 2) (hc' : ∀ t, |c t| ≤ 2)
    (hd : ∀ t, HasDerivAt (fun s => b s * s) (c t) t) (n) (a : X) :
    ⟪G,(mul_test (lpCont (modeGrad_cont n a)) (hc.comp_aestronglyMeasurable hp.1)
      (fun x => hc' (p x))).toLp _⟫ =
    eig n * ⟪hp.toLp _,(mul_test (lpCont (mode_cont n a)) (hb.comp_aestronglyMeasurable hp.1)
      (fun x => hb' (p x))).toLp _⟫ := by
  obtain ⟨w,hw',ht⟩ := mem_closure_iff_seq_limit.mp
    (show WithLp.toLp 2 (hp.toLp p,G) ∈ closure (smoothGraph : Set GraphSpace) from hw)
  have hx := ((WithLp.prod_continuous_ofLp 2 ScalarL2 VectorL2).tendsto _).comp ht
  have hy : ∀ i, SmoothPair (w i) := hw'
  unfold SmoothPair at hy
  choose F H hF hH hD h1 h2 using hy
  let q (i) (x : X) := F i x.val
  have hq i : MemLp (q i) 2 uniform :=
    lpCont ((hF i).continuous.comp continuous_subtype_val)
  have ht1 : Tendsto (fun i => (hq i).toLp _) atTop (𝓝 (hp.toLp p)) := by
    simp_rw [show ∀ i, (hq i).toLp _ = (w i).ofLp.1 from fun i => (h1 i).symm]
    exact hx.fst_nhds
  have ht2 : Tendsto (fun i => (lpCont (hH i)).toLp _) atTop (𝓝 G) := by
    simp_rw [← h2]; exact hx.snd_nhds
  obtain ⟨r,hr,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht1).exists_seq_tendsto_ae
  have hqr : ∀ᵐ x ∂uniform, Tendsto (fun i => q (r i) x) atTop (𝓝 (p x)) := by
    filter_upwards [hlim,hp.coeFn_toLp,ae_all_iff.mpr (fun i => (hq i).coeFn_toLp)] with x h e k
    simpa only [e,k] using h
  have tb := test_limit (lpCont (mode_cont n a))
    (fun i => hb.comp_aestronglyMeasurable (hq (r i)).1) (fun i x => hb' _)
    (hb.comp_aestronglyMeasurable hp.1) (fun x => hb' _) (hqr.mono fun x h => (hb.tendsto _).comp h)
  have tc := test_limit (lpCont (modeGrad_cont n a))
    (fun i => hc.comp_aestronglyMeasurable (hq (r i)).1) (fun i x => hc' _)
    (hc.comp_aestronglyMeasurable hp.1) (fun x => hc' _) (hqr.mono fun x h => (hc.tendsto _).comp h)
  refine tendsto_nhds_unique_of_eventuallyEq (((ht2.comp hr.tendsto_atTop).inner (𝕜 := ℝ) tc))
    (tendsto_const_nhds.mul ((ht1.comp hr.tendsto_atTop).inner (𝕜 := ℝ) tb)) ?_
  refine Eventually.of_forall fun i => ?_
  let j := r i
  have hC : ContDiff ℝ 1 (fun s => b s * s) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt,by
      rw [show deriv (fun s => b s*s) = c from funext fun t => (hd t).deriv]; exact hc⟩
  have hG : Continuous (fun x => c (q j x) • H j x) :=
    (hc.comp ((hF j).continuous.comp continuous_subtype_val)).smul (hH j)
  have hS := sobolev_of_extension (hC.comp (hF j)) hG (by
    intro x v
    rw [real_inner_smul_left,hD j x v,
      ((hd _).comp_hasFDerivAt x.val (((hF j).differentiable le_rfl _).hasFDerivAt)).fderiv,
      ContinuousLinearMap.smul_apply,smul_eq_mul])
  have h := hS.mode_pair n a
  unfold Y DY at h
  simp only [Function.comp_apply,pair_L2,real_inner_smul_right,real_inner_smul_left,
    RCLike.inner_apply,conj_trivial,smul_eq_mul] at h ⊢
  simpa only [q,j,mul_assoc,mul_left_comm,mul_comm] using h


private def mask (t : ℝ) : ℝ := if t = 0 then 0 else 1
private def scale (i : ℕ) (t : ℝ) := (1 + (i:ℝ)*t^2)⁻¹
private def cut (i : ℕ) (t : ℝ) := 1 - scale i t
private def diffCut (i : ℕ) (t : ℝ) := 1 + scale i t - 2*(scale i t)^2

private lemma cut_props (i : ℕ) :
    Continuous (cut i) ∧ Continuous (diffCut i) ∧ (∀ t, |cut i t| ≤ 2) ∧
      (∀ t, |diffCut i t| ≤ 2) ∧
      ∀ t, HasDerivAt (fun s => cut i s * s) (diffCut i t) t := by
  have hp (t : ℝ) : 1 ≤ 1 + (i:ℝ)*t^2 := by simp; positivity
  have hz (t : ℝ) : 1 + (i:ℝ)*t^2 ≠ 0 := by positivity
  have h (t) : scale i t ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold scale; positivity, inv_le_one_of_one_le₀ (hp t)⟩
  have hc : Continuous (scale i) := Continuous.inv₀ (by fun_prop) hz
  refine ⟨continuous_const.sub hc,by unfold diffCut; fun_prop,?_,?_,?_⟩
  · intro t; unfold cut; rw [abs_le]; constructor <;> linarith [(h t).1,(h t).2]
  · intro t
    unfold diffCut
    rw [abs_le]
    constructor <;> nlinarith [(h t).1,(h t).2,sq_nonneg (scale i t)]
  · intro t
    have ha := ((((hasDerivAt_id' t).pow 2).const_mul (i:ℝ)).const_add 1).inv (hz t)
    convert (ha.const_sub 1).mul (hasDerivAt_id' t) using 1
    simp only [diffCut,scale,Pi.inv_apply,Pi.pow_apply]
    field_simp
    ring

private lemma cut_lim (t : ℝ) :
    Tendsto (fun i => cut i t) atTop (𝓝 (mask t)) ∧
    Tendsto (fun i => diffCut i t) atTop (𝓝 (mask t)) := by
  by_cases ht : t = 0
  · subst t; norm_num [cut,diffCut,scale,mask,tendsto_const_nhds]
  have hh : Tendsto (fun i => scale i t) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop (1:ℝ)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero ht))).inv_tendsto_atTop
  constructor
  · simpa [mask,ht,cut] using (tendsto_const_nhds (x := (1:ℝ))).sub hh
  · simpa [mask,ht,diffCut] using ((tendsto_const_nhds (x := (1:ℝ))).add hh).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul (hh.pow 2))


/-- Remove the part over the zero set without changing the weak mode
identities. This is the locality statement needed for separation. -/
lemma local_field {p : X → ℝ} {g : X → V} (h : Sobolev p g) (hm : Measurable p) :
    ∃ (u : X → V) (hu : MemLp u 2 uniform), (∀ᵐ x ∂uniform, p x = 0 → u x = 0) ∧
    energy u ≤ energy g ∧ ∀ n a, ⟪hu.toLp u,DY n a⟫ = eig n * ⟪h.lp.toLp p,Y n a⟫ := by
  obtain ⟨w,hw,h1,h2⟩ := graph_approx h
  let G := w.ofLp.2
  have hw' : WithLp.toLp 2 (h.lp.toLp p,G) ∈ smoothGraph.topologicalClosure := by
    rw [← h1]; exact hw
  let b (x) := mask (p x)
  have hb : AEStronglyMeasurable b uniform :=
    (Measurable.ite (measurableSet_eq_fun hm measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  have hb' (x) : |b x| ≤ 2 := by unfold b mask; split <;> norm_num
  let u (x) := b x • G x
  have hu : MemLp u 2 uniform := mul_test (Lp.memLp G) hb hb'
  refine ⟨u,hu,Eventually.of_forall fun x e => by simp [u,b,mask,e],?_,?_⟩
  · rw [← energy_norm hu]
    apply le_trans _ h2
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx]
    change ‖b x • G x‖ ≤ ‖G x‖
    unfold b mask
    split <;> simp
  intro n a
  have t1 := test_limit (lpCont (mode_cont n a))
    (fun i => (cut_props i).1.comp_aestronglyMeasurable h.lp.1)
    (fun i x => (cut_props i).2.2.1 (p x)) hb hb'
    (Eventually.of_forall fun x => (cut_lim _).1)
  have t2 := test_limit (lpCont (modeGrad_cont n a))
    (fun i => (cut_props i).2.1.comp_aestronglyMeasurable h.lp.1)
    (fun i x => (cut_props i).2.2.2.1 (p x)) hb hb'
    (Eventually.of_forall fun x => (cut_lim _).2)
  have he := tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds (x := G)).inner (𝕜 := ℝ) t2)
    ((tendsto_const_nhds (x := eig n)).mul
      ((tendsto_const_nhds (x := h.lp.toLp _)).inner (𝕜 := ℝ) t1))
    (Eventually.of_forall fun i => weighted_identity h.lp G hw' (cut i) (diffCut i)
      (cut_props i).1 (cut_props i).2.1 (cut_props i).2.2.1 (cut_props i).2.2.2.1
      (cut_props i).2.2.2.2 n a)
  have he' (x) : p x * (b x • mode n a x) = p x * mode n a x := by
    by_cases hx : p x = 0 <;> simp [hx,b,mask]
  nth_rw 1 [← Lp.toLp_coeFn G (Lp.memLp G)] at he
  rw [pair_L2,pair_real] at he
  unfold DY Y
  rw [pair_L2,pair_real]
  simp only [real_inner_smul_right,he'] at he
  simpa only [u,real_inner_smul_left] using he

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

lemma Smooth.sob {p : X → ℝ} (h : Smooth p) : ∃ g, Sobolev p g := by
  obtain ⟨f,hf,he⟩ := h
  rw [show p = fun x => f x.val from funext he]
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  let D (x : X) := (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x.val)
  have hD : Continuous D :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      ((hf'.continuous_fderiv le_rfl).comp continuous_subtype_val)
  refine ⟨fun x => tangent (D x) x,sobolev_of_extension hf' ?_ ?_⟩
  · unfold tangent proj
    fun_prop
  · intro x v
    have he' : ⟪D x,tangent v x⟫ = fderiv ℝ f x.val (tangent v x) :=
      InnerProductSpace.toDual_symm_apply
    rw [← he',tangent,tangent,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm v x.val]
    unfold proj
    ring

lemma sep_nonempty (N : ℕ) : (sepSet N).Nonempty := by
  obtain ⟨p,hp,hn,hi,ht,hs⟩ := smooth_zero N
  obtain ⟨g,hg⟩ := hp.sob
  exact ⟨energy g,p,g,⟨hg,Eventually.of_forall hn,hi,ht⟩,hs,rfl⟩

lemma sep_admissible {N : ℕ} {p : X → ℝ} {g : X → V}
    (hp : Admissible N p g) (hs : chi (areaLaw p) = 0) :
    2*lambdaStar N ≤ energy g := by
  obtain ⟨q,hm,hn,he,hq,he'⟩ := density_rep hp.sob hp.nn
  have hi := (integral_congr_ae he.symm).trans hp.mass
  have ht := hp.matchU
  rw [he'] at ht hs
  obtain ⟨u,hu,hz,hb,hE⟩ := local_field hq hm
  have ha := odd_lower hq.lp hn hi (zero_product hq.lp hm hn hi hs)
  have hh := sep_estimate hq.lp hm hn hi ht hs hu hz hE
  exact le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (star_pos N).le) ha) (hh.trans hb)

/-- Lower estimate in Theorem 9.2. -/
theorem separationLower (N : ℕ) : 2*lambdaStar N ≤ sepEnergy N := by
  apply le_csInf (sep_nonempty N)
  rintro E ⟨p,g,hp,hs,rfl⟩
  exact sep_admissible hp hs

/-- The absolute lower constant in Theorem 9.6. -/
theorem quadraticLower (N : ℕ) : 2*((N:ℝ)+1)^2 ≤ sepEnergy N := by
  have hh : (N:ℝ) + 1 ≤ nextOdd N := by exact_mod_cast (nextOdd_spec N).1
  apply le_trans _ (separationLower N)
  unfold lambdaStar eig
  nlinarith [Nat.cast_nonneg (α := ℝ) N]
end AntipodalAffinity
end
