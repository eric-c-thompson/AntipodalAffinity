import AntipodalAffinity.SphericalPolynomials
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped ContDiff Topology
abbrev V := Space 3
abbrev X := Sphere 3

def tangent (v : V) (x : X) := v - proj v x • x.val

@[fun_prop] lemma tangent_cont (v : V) : Continuous (tangent v) :=
  continuous_const.sub ((continuous_proj v).smul continuous_subtype_val)

/-- Weak tangential gradient tested against the projected fields
φ(x)(v − ⟨v,x⟩x). Their divergence is Dφ applied to that projection minus 2φ⟨v,x⟩. -/
structure Sobolev (p : X → ℝ) (g : X → V) : Prop where
  lp : MemLp p 2 uniform
  lg : MemLp g 2 uniform
  tan : ∀ᵐ x ∂uniform, ⟪g x,x.val⟫ = 0
  weak : ∀ (v : V) (φ : V → ℝ), ContDiff ℝ 1 φ →
    (∫ x, ⟪g x,v⟫ * φ x.val ∂uniform) =
      ∫ x, p x * (2*proj v x*φ x.val - fderiv ℝ φ x.val (tangent v x)) ∂uniform

def energy (g : X → V) := ∫ x, ‖g x‖^2 ∂uniform

def skew (a b x : V) := ⟪a,x⟫ • b - ⟪b,x⟫ • a

private def refl (u : V) := (Submodule.span ℝ {u}).reflection

private def spin (a b : V) (t : ℝ) := (refl a).trans (refl (a+t • b))

private lemma spin_formula (a b : V) (ha : ‖a‖ = 1) (hab : ⟪a,b⟫ = 0)
    (t : ℝ) (y : V) :
    spin a b t y =
      (2*(⟪a,y⟫-t*⟪b,y⟫)/(1+t^2*‖b‖^2)) • (a+t • b) - (2*⟪a,y⟫) • a + y := by
  have he : ‖a+t • b‖^2 = 1+t^2*‖b‖^2 := by
    rw [norm_add_sq_real,ha,real_inner_smul_right,hab,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  simp only [spin,refl,LinearIsometryEquiv.trans_apply,Submodule.reflection_apply,
    Submodule.starProjection_singleton,he,ha,one_pow,RCLike.ofReal_real_eq_id,id_eq,
    div_one,two_smul,inner_sub_right,inner_add_right,inner_add_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,show ⟪b,a⟫ = 0 by rw [real_inner_comm,hab]]
  module

private lemma spin_deriv (a b : V) (ha : ‖a‖ = 1) (hab : ⟪a,b⟫ = 0) (y : V) :
    HasDerivAt (fun t => spin a b t y) ((2:ℝ) • skew a b y) 0 := by
  simp_rw [spin_formula a b ha hab]
  have ht := hasDerivAt_id' (0:ℝ)
  have hr := (((ht.pow 2).mul_const (‖b‖^2)).const_add 1)
  have hl := ((ht.mul_const ⟪b,y⟫).const_sub ⟪a,y⟫).const_mul 2
  convert ((((hl.div hr (by simp)).smul ((ht.smul_const b).const_add a)).sub_const
    ((2*⟪a,y⟫) • a)).add_const y) using 1
  simp [skew]
  module


lemma spin_integral (a b : V) (ha : ‖a‖ = 1) (hab : ⟪a,b⟫ = 0)
    {F : V → ℝ} (hf : ContDiff ℝ 1 F) :
    (∫ x : X, fderiv ℝ F x.val (skew a b x.val) ∂uniform) = 0 := by
  let H : ℝ × V → ℝ := fun z => F (spin a b z.1 z.2)
  have hh : ContDiff ℝ 1 H := by
    apply hf.comp
    simp_rw [spin_formula a b ha hab]
    have hm (u : V) : ContDiff ℝ 1 (fun z : ℝ × V => ⟪u,z.2⟫) :=
      ContDiff.inner ℝ contDiff_const contDiff_snd
    exact (((contDiff_const.mul ((hm a).sub (contDiff_fst.mul (hm b)))).div
      (by fun_prop) (fun z => by positivity) |>.smul
      (contDiff_const.add (contDiff_fst.smul contDiff_const))).sub
      ((contDiff_const.mul (hm a)).smul contDiff_const) |>.add contDiff_snd)
  let G (t : ℝ) (x : X) := fderiv ℝ H (t,x.val) (1,0)
  have hd (t : ℝ) (x : X) : HasDerivAt (fun s => H (s,x.val)) (G t x) t :=
    ((hh.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x.val))
  have hc : Continuous (Function.uncurry G) :=
    ((hh.continuous_fderiv le_rfl).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).clm_apply continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℝ) 1).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn hc.continuousOn
  have hi (t : ℝ) : Continuous (fun x : X => H (t,x.val)) :=
    hh.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := uniform)
    (F := fun t (x : X) => H (t,x.val)) (F' := G) (x₀ := (0:ℝ))
    (bound := fun _ => C) zero_lt_one (Eventually.of_forall fun t => (hi t).aestronglyMeasurable)
    (intCont uniform (hi _)) (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x t ht => hC (t,x) ⟨Metric.ball_subset_closedBall ht,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun x t _ => hd t x)).2
  have he (t) : (∫ x : X, H (t,x.val) ∂uniform) = ∫ x : X, F x.val ∂uniform := by
    have ht := integral_map (turn_cont (spin a b t)).measurable.aemeasurable
      (μ := uniform) (hf.continuous.comp (continuous_subtype_val
        (p := fun y => y ∈ Metric.sphere (0:V) 1))).aestronglyMeasurable
    rw [turn_area] at ht
    exact ht.symm
  have he' (x : X) : G 0 x = 2 * fderiv ℝ F x.val (skew a b x.val) := by
    have h' := (hd 0 x).unique (((hf.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt
      0 (spin_deriv a b ha hab x.val))
    simpa [spin_formula a b ha hab,map_smul] using h'
  simp only [he,he',integral_const_mul] at h
  linarith [h.unique (hasDerivAt_const _ _)]


lemma skew_integral (a v : V) (ha : ‖a‖ = 1)
    {F : V → ℝ} (hf : ContDiff ℝ 1 F) :
    (∫ x : X, ⟪a,x.val⟫ * fderiv ℝ F x.val (skew a v x.val) +
      (⟪a,x.val⟫ * ⟪a,v⟫ - ⟪v,x.val⟫) * F x.val ∂uniform) = 0 := by
  let b := v - ⟪a,v⟫ • a
  have hb : ⟪a,b⟫ = 0 := by
    simp [b,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha]
  let l := innerSL ℝ a
  have h := spin_integral a b ha hb (l.contDiff.mul hf)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  have he : skew a b x.val = skew a v x.val := by
    simp only [skew,b,inner_sub_left,real_inner_smul_left]
    module
  have hl : l (skew a v x.val) = ⟪a,x.val⟫ * ⟪a,v⟫ - ⟪v,x.val⟫ := by
    change ⟪a,skew a v x.val⟫ = _
    simp [skew,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha]
  change _ = fderiv ℝ ((l : V → ℝ) * F) x.val _
  rw [fderiv_mul l.differentiableAt (hf.differentiable le_rfl _),
    l.hasFDerivAt.fderiv,he,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,hl,smul_eq_mul,smul_eq_mul,mul_comm (F _)]
  rfl

lemma surface_ibp (v : V) {F : V → ℝ} (hf : ContDiff ℝ 1 F) :
    (∫ x : X, fderiv ℝ F x.val (tangent v x) - 2*proj v x*F x.val ∂uniform) = 0 := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let H (i : Fin 3) (x : X) := ⟪B i,x.val⟫ * fderiv ℝ F x.val (skew (B i) v x.val) +
      (⟪B i,x.val⟫ * ⟪B i,v⟫ - ⟪v,x.val⟫) * F x.val
  have h (i) : Continuous (H i) := by
    have hF := (hf.continuous_fderiv le_rfl).comp (continuous_subtype_val
      (p := fun y => y ∈ Metric.sphere (0:V) 1))
    have h1 := hf.continuous
    exact ((continuous_proj _).mul (hF.clm_apply (by unfold skew; fun_prop))).add
      (Continuous.mul (by fun_prop) (h1.comp continuous_subtype_val))
  have he (x : X) : ∑ i, H i x =
      fderiv ℝ F x.val (tangent v x) - 2*proj v x*F x.val := by
    have ha : ∑ i, ⟪B i,x.val⟫ ^ 2 = 1 := by
      simpa [Real.norm_eq_abs] using B.sum_sq_norm_inner_right x.val
    have hb : ∑ i, ⟪B i,x.val⟫ • B i = x.val := by
      simpa [OrthonormalBasis.repr_apply_apply] using B.sum_repr x.val
    have hc : ∑ i, ⟪B i,x.val⟫ * ⟪B i,v⟫ = ⟪v,x.val⟫ := by
      simp_rw [real_inner_comm x.val (B _)]
      rw [B.sum_inner_mul_inner,real_inner_comm]
    have hh : ∑ i, ⟪B i,x.val⟫ • skew (B i) v x.val = tangent v x := by
      simp only [skew,smul_sub,smul_smul,Finset.sum_sub_distrib]
      simp_rw [← sq, ← Finset.sum_smul,ha,one_smul]
      simp_rw [mul_comm _ ⟪v,x.val⟫,mul_smul,← Finset.smul_sum,hb]
      rfl
    unfold H
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,hc,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← hh,map_sum]
    simp only [map_smul,smul_eq_mul,proj,Nat.cast_ofNat]
    ring
  simp_rw [← he]
  rw [integral_finset_sum _ (fun i _ => intCont _ (h i))]
  exact Finset.sum_eq_zero fun i _ => skew_integral _ _ (B.orthonormal.1 i) hf


lemma lpCont {E : Type} [NormedAddCommGroup E] {f : X → E}
    (h : Continuous f) : MemLp f 2 uniform :=
  h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma tangent_orth (v : V) (x : X) : ⟪tangent v x,x.val⟫ = 0 := by
  simp [tangent,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,proj]

lemma sobolev_of_extension {F : V → ℝ} {g : X → V} (hF : ContDiff ℝ 1 F)
    (hg : Continuous g) (hd : ∀ (x : X) v, ⟪g x,v⟫ = fderiv ℝ F x.val (tangent v x)) :
    Sobolev (fun x : X => F x.val) g := by
  refine ⟨lpCont (hF.continuous.comp continuous_subtype_val),lpCont hg,?_,?_⟩
  · exact Eventually.of_forall fun x => by
      rw [hd]; simp [tangent,proj,real_inner_self_eq_norm_sq]
  intro v φ hφ
  have he (x : X) : fderiv ℝ (F * φ) x.val (tangent v x) - 2*proj v x*(F * φ) x.val =
      ⟪g x,v⟫ * φ x.val - F x.val * (2*proj v x*φ x.val - fderiv ℝ φ x.val (tangent v x)) := by
    rw [fderiv_mul (hF.differentiable le_rfl _) (hφ.differentiable le_rfl _),
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,Pi.mul_apply,smul_eq_mul,smul_eq_mul,hd]; ring
  have h := surface_ibp v (F := F * φ) (hF.mul hφ)
  simp_rw [he] at h
  have hc : Continuous (fun x : X => fderiv ℝ φ x.val (tangent v x)) :=
    ((hφ.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply (tangent_cont _)
  have h1 := hF.continuous
  have h2 := hφ.continuous
  rw [integral_sub (intCont _ (by fun_prop)) (intCont _ (by fun_prop))] at h
  exact sub_eq_zero.mp h

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

abbrev ScalarL2 := Lp ℝ 2 uniform
abbrev VectorL2 := Lp V 2 uniform

lemma pair_L2 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : X → E} (hf : MemLp f 2 uniform) (hg : MemLp g 2 uniform) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, ⟪f x,g x⟫ ∂uniform := by
  rw [L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.and hg.coeFn_toLp |>.mono
    fun _ hx => by simp only [hx.1,hx.2])

lemma pair_real {f g : X → ℝ} (hf : MemLp f 2 uniform) (hg : MemLp g 2 uniform) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x * g x ∂uniform := by
  simp [pair_L2 hf hg,RCLike.inner_apply,mul_comm]

lemma leg_smooth (n : ℕ) : ContDiff ℝ 1 (leg n) ∧ ContDiff ℝ 1 (slope n) := by
  induction n with
  | zero => exact ⟨contDiff_const,contDiff_const⟩
  | succ n h =>
    have h1 := h.1
    have h2 := h.2
    constructor
    · rw [show leg (n+1) = fun x => x*leg n x + (x^2-1)*slope n x/(n+1:ℝ) from rfl]
      fun_prop
    · rw [show slope (n+1) = fun x => x*slope n x + (n+1:ℝ)*leg n x from rfl]
      fun_prop

def mode (n : ℕ) (a : X) (y : X) := leg n (proj a.val y)
def modeGrad (n : ℕ) (a : X) (y : X) := slope n (proj a.val y) • tangent a.val y

@[fun_prop] lemma mode_cont (n) (a) : Continuous (mode n a) :=
  (continuous_leg n).comp (continuous_proj a.val)
@[fun_prop] lemma modeGrad_cont (n) (a) : Continuous (modeGrad n a) :=
  ((continuous_slope n).comp (continuous_proj a.val)).smul (tangent_cont _)

def Y (n : ℕ) (a : X) : ScalarL2 := (lpCont (mode_cont n a)).toLp _
def DY (n : ℕ) (a : X) : VectorL2 := (lpCont (modeGrad_cont n a)).toLp _

lemma mode_sobolev (n) (a) : Sobolev (mode n a) (modeGrad n a) := by
  let l := innerSL ℝ a.val
  apply sobolev_of_extension ((leg_smooth n).1.comp l.contDiff) (modeGrad_cont n a)
  intro x v
  have h := ((leg_diff n (l x.val)).1.comp_hasFDerivAt x.val l.hasFDerivAt).fderiv
  rw [h,ContinuousLinearMap.smul_apply,smul_eq_mul,modeGrad,real_inner_smul_left]
  change _ = slope n (proj a.val x) * ⟪a.val,tangent v x⟫
  rw [tangent,tangent,inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    real_inner_comm v x.val]
  unfold proj; ring

lemma sphere_ode (n : ℕ) (z : ℝ) :
    2*z*slope n z - deriv (slope n) z * (1-z^2) = eig n * leg n z := by
  have h := ((((hasDerivAt_id' z).pow 2).sub_const 1).mul
    (((leg_smooth n).2.differentiable le_rfl z).hasDerivAt)).unique
      (show HasDerivAt ((fun y => y^2 - 1) * slope n) _ z from (leg_diff n z).2)
  norm_num at h
  linarith

/-- The spherical eigenvalue identity with a weak Sobolev test. -/
theorem Sobolev.mode_pair {p : X → ℝ} {g : X → V} (hp : Sobolev p g) (n : ℕ) (a : X) :
    ⟪hp.lg.toLp g,DY n a⟫ = eig n * ⟪hp.lp.toLp p,Y n a⟫ := by
  let l := innerSL ℝ a.val
  have hw := hp.weak a.val _ ((leg_smooth n).2.comp l.contDiff)
  unfold Y DY
  rw [pair_L2,pair_real]
  refine Eq.trans (integral_congr_ae ?_) (hw.trans ?_)
  · filter_upwards [hp.tan] with x hx
    simp [modeGrad,tangent,real_inner_smul_right,inner_sub_right,hx,mul_comm,l,proj]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have hd := (((leg_smooth n).2.differentiable le_rfl
      (l x.val)).hasDerivAt.comp_hasFDerivAt x.val l.hasFDerivAt).fderiv
    dsimp only
    rw [hd,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have h : l (tangent a.val x) = 1 - proj a.val x ^ 2 := by
      change ⟪a.val,tangent a.val x⟫ = _
      simp [tangent,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,proj,sq]
    rw [h]
    change p x * (2 * proj a.val x * slope n (proj a.val x) -
      deriv (slope n) (proj a.val x) * _) = _
    rw [sphere_ode]; unfold mode; ring

lemma mode_pair (n m : ℕ) (a b : X) :
    ⟪DY n a,DY m b⟫ = eig m * ⟪Y n a,Y m b⟫ :=
  (mode_sobolev n a).mode_pair m b

lemma mode_disjoint {n m : ℕ} (h : n ≠ m) (a b : X) : ⟪Y n a,Y m b⟫ = 0 := by
  have hx := mode_pair m n b a
  rw [real_inner_comm,real_inner_comm (Y n a),mode_pair] at hx
  have he : (m:ℝ) ≠ n := by exact_mod_cast h.symm
  have hn : eig m ≠ eig n := by
    unfold eig
    rcases he.lt_or_gt with hh|hh <;> nlinarith
  exact (mul_eq_zero.mp (show (eig m - eig n)*⟪Y n a,Y m b⟫ = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hn)

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped Topology

def linObs (v : V) : C(X,ℝ) := ⟨proj v,continuous_proj v⟩
def powers : Submodule ℝ C(X,ℝ) :=
  Submodule.span ℝ {p | ∃ (a : V) (m : ℕ), p = linObs a ^ m}

lemma pow_mem (a : V) (m : ℕ) : linObs a ^ m ∈ powers :=
  Submodule.subset_span ⟨a,m,rfl⟩

/-- Polarization by differentiation in the uniform norm. -/
lemma pow_times (a b : V) (m : ℕ) :
    linObs a ^ m * linObs b ∈ powers.topologicalClosure := by
  have h := ((((hasDerivAt_id' (0:ℝ)).smul_const (linObs b)).const_add
    (linObs a)).fun_pow (m+1))
  have hm (t : ℝ) : (linObs a + t • linObs b)^(m+1) ∈ powers := by
    rw [show linObs a + t • linObs b = linObs (a+t • b) by
      ext; simp [linObs,proj,inner_add_left,real_inner_smul_left]]
    exact pow_mem _ _
  have hh := isClosed_closure.mem_of_tendsto h.tendsto_slope_zero
    (Eventually.of_forall fun t => (subset_closure (powers.smul_mem t⁻¹
      (powers.sub_mem (hm (0+t)) (hm 0))) : _ ∈ closure (powers : Set C(X,ℝ))))
  simp only [zero_smul,add_zero,Nat.add_sub_cancel,mul_assoc] at hh
  apply (powers.topologicalClosure.smul_mem_iff (show (↑(m+1):ℝ) ≠ 0 by positivity)).mp
  rw [Algebra.smul_def,map_natCast]
  simpa using hh

def preserving : Subalgebra ℝ C(X,ℝ) where
  carrier := {p | ∀ q ∈ powers.topologicalClosure, q*p ∈ powers.topologicalClosure}
  mul_mem' := fun ha hb q hq => by rw [← mul_assoc]; exact hb _ (ha q hq)
  add_mem' := fun ha hb q hq => by rw [mul_add]; exact Submodule.add_mem _ (ha q hq) (hb q hq)
  algebraMap_mem' := fun r q hq => by
    rw [mul_comm,← Algebra.smul_def]
    exact Submodule.smul_mem _ r hq
  one_mem' := fun q hq => by rwa [mul_one]
  zero_mem' := fun q _ => by rw [mul_zero]; exact Submodule.zero_mem _

lemma powers_dense : Dense (powers : Set C(X,ℝ)) := by
  have ha (a : V) : linObs a ∈ preserving := by
    intro q hq
    apply closure_minimal (s := (powers : Set C(X,ℝ)))
      (t := {p | p*linObs a ∈ powers.topologicalClosure}) _
      (powers.isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)) hq
    intro p hp
    change p ∈ powers at hp
    change p*linObs a ∈ powers.topologicalClosure
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨b,m,rfl⟩ := hp; exact pow_times _ _ _
    | zero => simp
    | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
    | smul r _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  have hs : preserving.SeparatesPoints := by
    intro x y h
    let v := x.val-y.val
    refine ⟨_,⟨linObs v,ha v,rfl⟩,?_⟩
    intro he
    have hz : ⟪v,v⟫ = 0 := by
      change ⟪v,x.val-y.val⟫ = 0
      rw [inner_sub_right,sub_eq_zero]; exact he
    exact h (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz)))
  intro p
  have he := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    preserving hs p
  apply closure_minimal (s := (preserving : Set C(X,ℝ)))
    (t := (powers.topologicalClosure : Set C(X,ℝ))) _ powers.isClosed_topologicalClosure he
  intro q hq
  have h1 : (1 : C(X,ℝ)) ∈ powers := by simpa using pow_mem 0 0
  simpa using (show q ∈ preserving from hq) 1 (subset_closure h1)


def harmonicSpan := Submodule.span ℝ {f : ScalarL2 | ∃ n a, f = Y n a}

abbrev toH := (ContinuousMap.toLp 2 uniform ℝ : C(X,ℝ) →L[ℝ] ScalarL2)

def obsMode (n : ℕ) (a : X) : C(X,ℝ) := ⟨mode n a,mode_cont n a⟩

lemma mode_image (n) (a) : toH (obsMode n a) = Y n a := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp uniform _).trans (lpCont (mode_cont n a)).coeFn_toLp.symm

lemma mode_power_test (a : X) (m n : ℕ) (B : Submodule ℝ ScalarL2)
    (hB : ∀ j ≤ m+n, Y j a ∈ B) :
    toH (linObs a.val ^ m * obsMode n a) ∈ B := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero,one_mul,mode_image]
    exact hB n (by omega)
  | succ m ih =>
    rw [pow_succ,mul_assoc]
    cases n with
    | zero =>
      rw [show linObs a.val * obsMode 0 a = obsMode 1 a by
        ext; simp [obsMode,linObs,mode,leg_succ,flux]]
      exact ih _ (fun j hj => hB j (by omega))
    | succ n =>
      have he : linObs a.val * obsMode (n+1) a = (2*n+3:ℝ)⁻¹ •
          ((n+2:ℝ) • obsMode (n+2) a + (n+1:ℝ) • obsMode n a) := by
        ext x
        simp [linObs,obsMode,mode]
        field_simp
        linear_combination -bonnet n (proj a.val x)
      rw [he,mul_smul_comm,mul_add,mul_smul_comm,mul_smul_comm,
        map_smul,map_add,map_smul,map_smul]
      exact B.smul_mem _ (B.add_mem (B.smul_mem _ (ih _ (fun j hj => hB j (by omega))))
        (B.smul_mem _ (ih _ (fun j hj => hB j (by omega)))))

lemma powers_test (v : V) (m : ℕ) (B : Submodule ℝ ScalarL2)
    (hB : ∀ j ≤ m, ∀ a, Y j a ∈ B) : toH (linObs v ^ m) ∈ B := by
  have h (a : X) : toH (linObs a.val ^ m) ∈ B := by
    simpa only [show obsMode 0 a = 1 from ContinuousMap.ext fun _ => rfl,mul_one]
      using mode_power_test a m 0 B (fun j hj => hB j hj a)
  by_cases hv : v = 0
  · subst v
    obtain ⟨x,_⟩ := (Eventually.of_forall (fun _ : X => True.intro) : ∀ᵐ _ ∂uniform, True).exists
    cases m with
    | zero => simpa using h x
    | succ m => simp [show linObs 0 = 0 by ext; simp [linObs,proj]]
  let a : X := ⟨‖v‖⁻¹ • v,by simp [norm_smul,norm_ne_zero_iff.mpr hv]⟩
  have hh : ‖v‖ • a.val = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have he : linObs v ^ m = ‖v‖^m • linObs a.val ^ m := by
    ext y
    simp only [ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,← mul_pow]
    change proj v y ^ m = (‖v‖ * ⟪a.val,y.val⟫)^m
    rw [← real_inner_smul_left,hh]; rfl
  rw [he,map_smul]
  exact B.smul_mem _ (h a)

/-- Completeness of the real zonal harmonics with arbitrary axes. -/
theorem modes_dense : Dense (harmonicSpan : Set ScalarL2) := by
  intro p
  have h : DenseRange toH := ContinuousMap.toLp_denseRange ℝ uniform ℝ (by norm_num)
  refine h.induction_on (p := fun x => x ∈ closure (harmonicSpan : Set ScalarL2)) p isClosed_closure ?_
  intro f
  refine map_mem_closure toH.continuous (powers_dense f) ?_
  intro g hg
  change g ∈ powers at hg
  change toH g ∈ harmonicSpan
  induction hg using Submodule.span_induction with
  | mem g h => obtain ⟨a,n,rfl⟩ := h; exact powers_test a n _ fun i _ b => Submodule.subset_span ⟨i,b,rfl⟩
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact harmonicSpan.add_mem h k
  | smul r _ _ h => rw [map_smul]; exact harmonicSpan.smul_mem r h

end AntipodalAffinity
end
