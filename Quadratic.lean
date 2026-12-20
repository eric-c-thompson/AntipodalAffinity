import AntipodalAffinity.SmallEnergy
import AntipodalAffinity.Grid
import AntipodalAffinity.Invisibility
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import AntipodalAffinity.Separation

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped Topology

abbrev UnitRange := Icc (-1:ℝ) 1

def intervalPolys : Subalgebra ℝ C(UnitRange,ℝ) where
  carrier := {f | ∃ n g, g ∈ uni n ∧ ∀ t : UnitRange, f t = g t.val}
  mul_mem' := by
    rintro f g ⟨m,u,hu,he⟩ ⟨n,v,hv,hf⟩
    exact ⟨_,_,uni_mul hu hv,fun x => by simp [he,hf]⟩
  add_mem' := by
    rintro f g ⟨m,u,hu,he⟩ ⟨n,v,hv,hf⟩
    exact ⟨max m n,u+v,(uni _).add_mem (uni_mono (le_max_left _ _) hu)
      (uni_mono (le_max_right _ _) hv),fun x => by simp [he,hf]⟩
  algebraMap_mem' := fun r => ⟨0,_,uni_const 0 r,fun _ => rfl⟩
  one_mem' := ⟨0,_,uni_const 0 1,fun _ => rfl⟩
  zero_mem' := ⟨0,_,uni_const 0 0,fun _ => rfl⟩

lemma interval_dense : Dense (intervalPolys : Set C(UnitRange,ℝ)) := by
  apply ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
  intro x y h
  exact ⟨_,⟨⟨Subtype.val,continuous_subtype_val⟩,⟨1,_,uni_id,fun _ => rfl⟩,rfl⟩,
    fun he => h (Subtype.ext he)⟩

lemma in_interval (a x : X) : proj a.val x ∈ UnitRange :=
  abs_le.mp (by simpa [proj] using abs_real_inner_le_norm a.val x.val)

lemma zonal_continuous (a : X) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (proj a.val x) ∂uniform) = (∫ t in (-1:ℝ)..1, f t)/2 := by
  by_contra h
  let c := (∫ x, f (proj a.val x) ∂uniform)
  let d := (∫ t in (-1:ℝ)..1, f t)
  have hd : 0 < |c - d/2| := abs_pos.mpr (sub_ne_zero.mpr h)
  let ε := |c-d/2|/3
  let F : C(UnitRange,ℝ) := ⟨_,hf.comp continuous_subtype_val⟩
  obtain ⟨u,⟨n,g,hg,he⟩,hu⟩ := Metric.mem_closure_iff.mp (interval_dense F) ε (by unfold ε; positivity)
  have hb (x : ℝ) (hx : x ∈ UnitRange) : ‖f x - g x‖ ≤ ε := by
    rw [← dist_eq_norm,← show u ⟨x,hx⟩ = g x from he _]
    exact (ContinuousMap.dist_apply_le_dist (f := F) (g := u) ⟨x,hx⟩).trans hu.le
  have hc := norm_integral_le_of_norm_le_const (μ := uniform)
    (f := fun x => f (proj a.val x) - g (proj a.val x))
    (Eventually.of_forall fun x => hb _ (in_interval a x))
  have hg' := uni_cont hg
  rw [integral_sub (intCont _ (show Continuous (fun x => f (proj a.val x)) by fun_prop))
    (intCont _ (show Continuous (fun x => g (proj a.val x)) by fun_prop)),zonal_poly a hg,Real.norm_eq_abs] at hc
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := fun x => f x - g x) (C := ε) (fun x hx => hb _ (by
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx; exact Ioc_subset_Icc_self hx))
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    Real.norm_eq_abs] at hi
  norm_num at hc hi
  change |c - _| ≤ _ at hc
  change |d - _| ≤ _ at hi
  unfold ε at hc hi
  rcases le_total c (d/2) with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at *
    linarith [(abs_le.mp hc).1,(abs_le.mp hi).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at *
    linarith [(abs_le.mp hc).2,(abs_le.mp hi).1]

private lemma axial_powers (a : X) (B : Submodule ℝ ScalarL2) (hw : ∀ j, Y j a ∈ B)
    {n : ℕ} {q : ℝ → ℝ} (hq : q ∈ uni n) :
    toH ⟨fun x => q (proj a.val x),(uni_cont hq).comp (continuous_proj a.val)⟩ ∈ B := by
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i,_,rfl⟩ := h
    have hh := mode_power_test a i 0 B (fun j _ => hw j)
    rw [show obsMode 0 a = 1 from ContinuousMap.ext fun _ => rfl,mul_one] at hh
    exact hh
  | zero => exact (show toH 0 ∈ B by simp)
  | add p q hp hq h k =>
    exact (show toH (⟨fun x => p (proj a.val x),(uni_cont hp).comp (continuous_proj a.val)⟩ +
      ⟨fun x => q (proj a.val x),(uni_cont hq).comp (continuous_proj a.val)⟩) ∈ B by rw [map_add];exact B.add_mem h k)
  | smul r p hp h =>
    exact (show toH (r • (⟨fun x => p (proj a.val x),(uni_cont hp).comp (continuous_proj a.val)⟩ : C(X,ℝ))) ∈ B by
      rw [map_smul];exact B.smul_mem _ h)

lemma axial_orth (a : X) (w : ScalarL2) (hw : ∀ i, ⟪w,Y i a⟫ = 0)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ⟪w,(lpCont (hf.comp (continuous_proj a.val))).toLp _⟫ = 0 := by
  let A : C(X,UnitRange) := ⟨fun x => ⟨_,in_interval a x⟩,
    (continuous_proj a.val).subtype_mk _⟩
  let F : C(UnitRange,ℝ) := ⟨_,hf.comp continuous_subtype_val⟩
  let l : ScalarL2 →L[ℝ] ℝ := innerSL ℝ w
  have he : toH (F.comp A) = (lpCont (hf.comp (continuous_proj a.val))).toLp _ := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp uniform _).trans
      (lpCont (hf.comp (continuous_proj a.val))).coeFn_toLp.symm
  rw [← he]
  apply closure_minimal (s := (intervalPolys : Set C(UnitRange,ℝ)))
    (t := {p | l (toH (p.comp A)) = 0}) ?_
    (isClosed_eq (l.continuous.comp (toH.continuous.comp
      (ContinuousMap.continuous_precomp A))) continuous_const) (interval_dense F)
  rintro u ⟨n,q,hq,hu⟩
  let B := LinearMap.ker l.toLinearMap
  have hq' : toH ⟨fun x => q (proj a.val x),(uni_cont hq).comp (continuous_proj a.val)⟩ ∈ B := by
    exact axial_powers a B hw hq
  change toH (u.comp A) ∈ B
  rw [show u.comp A = ⟨fun x => q (proj a.val x),(uni_cont hq).comp (continuous_proj a.val)⟩
    from ContinuousMap.ext fun x => hu (A x)]
  exact hq'

/-- Low-degree scalar moments about one axis suffice for all spherical
moments of a density about that axis. -/
lemma axial_match {N : ℕ} (a : X) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x : X, 0 ≤ f (proj a.val x))
    (ht : ∀ q ∈ uni N, (∫ t in (-1:ℝ)..1, f t * q t) = ∫ t in (-1:ℝ)..1, q t) :
    Matches N (areaLaw (fun x => f (proj a.val x))) := by
  let H t := f t - 1
  have hh : Continuous H := hf.sub continuous_const
  let u := (lpCont (hh.comp (continuous_proj a.val))).toLp _
  have hu (i : ℕ) (hi : i ≤ N) : ⟪u,Y i a⟫ = 0 := by
    unfold u Y
    rw [pair_real]
    have hi' := ht _ (uni_mono hi (uni_leg i))
    unfold mode
    change (∫ x, H (proj a.val x) * leg i (proj a.val x) ∂uniform) = 0
    rw [zonal_continuous a (show Continuous (fun t => H t * leg i t) by fun_prop)]
    simp only [H,sub_mul,one_mul]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_leg _).intervalIntegrable _ _),hi',sub_self,zero_div]
  let B := Submodule.span ℝ {p | ∃ n ≤ N, p = Y n a}
  have hb : B ≤ band N := Submodule.span_mono fun _ ⟨n,h,he⟩ => ⟨n,h,a,he⟩
  haveI := FiniteDimensional.of_injective (Submodule.inclusion hb) (Submodule.inclusion_injective _)
  intro q hq
  let y := (lpCont (poly_cont hq)).toLp _
  have hy : y ∈ band N := by
    have he : toH ⟨q,poly_cont hq⟩ = y := Lp.ext
      ((ContinuousMap.coeFn_toLp uniform _).trans (lpCont (poly_cont hq)).coeFn_toLp.symm)
    rw [← he]
    exact test_polys N _ (band N).closed_of_finiteDimensional
      (fun j hj b => Submodule.subset_span ⟨j,hj,b,rfl⟩) hq
  let v := B.starProjection y
  have hv : v ∈ B := B.starProjection_apply_mem y
  have hv' : ⟪u,v⟫ = 0 := by
    clear_value v
    induction hv using Submodule.span_induction with
    | mem x h => obtain ⟨j,hj,rfl⟩ := h;exact hu _ hj
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,zero_add]
    | smul r x _ hx => rw [real_inner_smul_right,hx,mul_zero]
  have he : ⟪u,y⟫ = 0 := by
    have hx : ⟪y - v,u⟫ = 0 := axial_orth a _ (by
      intro j
      by_cases hj : j ≤ N
      · exact (Submodule.mem_orthogonal' B _).mp
          (Submodule.sub_starProjection_mem_orthogonal y) _ (Submodule.subset_span ⟨j,hj,rfl⟩)
      exact band_orth (lt_of_not_ge hj) a ((band N).sub_mem hy (hb hv))) hh
    rw [real_inner_comm,inner_sub_right,hv',sub_zero] at hx; exact hx
  rw [areaLaw_int (by fun_prop) hn]
  unfold u y at he
  rw [pair_real] at he
  simp only [Function.comp_apply,H,sub_mul,one_mul] at he
  rw [integral_sub (intCont _ (show Continuous (fun x => f (proj a.val x)*q x) from
    (hf.comp (continuous_proj _)).mul (poly_cont hq))) (intCont _ (poly_cont hq))] at he
  exact sub_eq_zero.mp he

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

/-- A smooth window at a frequency above the sampling threshold preserves
the prescribed low-degree moments after weighting. -/
lemma cosine_powers {N : ℕ} {b : ℝ → ℝ} (hb : Continuous b)
    (hm : (∫ t in (0:ℝ)..π, b (cos t)) = 2) (i j : ℕ) (h : i+j ≤ N) :
    let w t := b (wave (2*N+1) t) * gridW (N/2) t
    (∫ t in (0:ℝ)..π, w t * (cos t ^ i * wave j t)) =
      ∫ t in (0:ℝ)..π, (cos t ^ i * wave j t) * sin t := by
  let w t := b (wave (2*N+1) t) * gridW (N/2) t
  have hw : Continuous w := by unfold w; fun_prop
  dsimp only
  change (∫ t in (0:ℝ)..π, w t * _) = _
  induction i generalizing j with
  | zero =>
    simp only [pow_zero,one_mul]
    have hx := (periodic_rule hb hm (2*N+1) (by omega)).exact (show j ≤ N by omega)
    unfold w
    simp only [mul_assoc]
    exact hx
  | succ i ih =>
    have he (t : ℝ) : cos t ^ (i+1) * wave j t =
        ((cos t ^ i * wave (1+j) t) + (cos t ^ i * wave (max 1 j-min 1 j) t))/2 := by
      rw [pow_succ,mul_assoc,show cos t = wave 1 t by simp [wave]]
      rw [wave_mul]
      simp [wave];ring
    simp_rw [he,mul_div_assoc',div_mul_eq_mul_div,mul_add,add_mul]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ih _ (by omega),ih _ (by omega)]

lemma cos_substitute {q : ℝ → ℝ} (hq : Continuous q) :
    (∫ z in (-1:ℝ)..1, q z) = ∫ t in (0:ℝ)..π, q (cos t) * sin t := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := cos) (f' := fun t => -sin t) (fun t _ => hasDerivAt_cos t)
    (continuous_sin.neg.continuousOn) hq
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,cos_zero,cos_pi] at h
  rw [intervalIntegral.integral_symm,← h,neg_neg]

lemma latitude_exact {N : ℕ} {b f : ℝ → ℝ} (hb : Continuous b)
    (hm : (∫ t in (0:ℝ)..π, b (cos t)) = 2) (hf : Continuous f)
    (he : ∀ t ∈ Icc (0:ℝ) π, f (cos t)*sin t =
      b (wave (2*N+1) t)*gridW (N/2) t) :
    ∀ q ∈ uni N, (∫ z in (-1:ℝ)..1, f z*q z) = ∫ z in (-1:ℝ)..1, q z := by
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i,hi,rfl⟩ := h
    rw [cos_substitute (by fun_prop),cos_substitute (by fun_prop)]
    have h := cosine_powers (N := N) hb hm i 0 (by omega)
    simp only [wave_zero,mul_one] at h
    refine Eq.trans (intervalIntegral.integral_congr ?_) h
    intro t ht
    rw [uIcc_of_le pi_pos.le] at ht
    dsimp only
    rw [mul_right_comm,he t ht]
  | zero => simp
  | add p q hp hq h k =>
    have h1 := uni_cont hp
    have h2 := uni_cont hq
    simp only [Pi.add_apply,mul_add]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),h,k]
  | smul r p _ h =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (f _) r,intervalIntegral.integral_const_mul,h]

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real
open scoped Topology ContDiff

def windowSet := Icc (3/4:ℝ) (4/5)

structure Window (b : ℝ → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  pos : 0 < B
  nn : ∀ t, 0 ≤ b t
  van : ∀ t ∉ windowSet, b t = 0
  bound : ∀ z : ℝ, |z| ≤ 1 → |b z| ≤ B ∧ |deriv b z| ≤ B
  mass : (∫ t in (0:ℝ)..π, b (cos t)) = 2

lemma window_exists : ∃ b B, Window b B := by
  let c : ℝ := 31/40
  let u : ContDiffBump c := ⟨1/80,1/40,by norm_num,by norm_num⟩
  have hu : ContDiff ℝ ∞ (u : ℝ → ℝ) := u.contDiff
  let m := ∫ t in (0:ℝ)..π, u (cos t)
  have hm : 0 < m := by
    apply intervalIntegral.integral_pos pi_pos (hu.continuous.comp continuous_cos).continuousOn
      (fun _ _ => u.nonneg)
    refine ⟨arccos c,⟨arccos_nonneg _,arccos_le_pi _⟩,?_⟩
    rw [Function.comp_apply,cos_arccos (by unfold c;norm_num) (by unfold c;norm_num)]
    exact u.pos_of_mem_ball (Metric.mem_ball_self (by change (0:ℝ) < 1/40; norm_num))
  let b t := (2/m)*u t
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul hu
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hb.continuous_deriv (by simp)).continuousOn
  refine ⟨b,max 1 (max C D),hb,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun t => mul_nonneg (by positivity) u.nonneg,?_,?_,?_⟩
  · intro t ht
    have hd : u.rOut ≤ dist t c := by
      rw [Real.dist_eq]
      change 1/40 ≤ |t-31/40|
      simp only [windowSet,mem_Icc,not_and_or] at ht
      rcases ht with h|h
      · linarith [neg_le_abs (t-31/40)]
      · linarith [le_abs_self (t-31/40)]
    simp [b,u.zero_of_le_dist hd]
  · intro z hz
    simpa [Real.norm_eq_abs] using And.intro
      ((hC z (abs_le.mp hz)).trans ((le_max_left C D).trans (le_max_right 1 _)))
      ((hD z (abs_le.mp hz)).trans ((le_max_right C D).trans (le_max_right 1 _)))
  · unfold b
    rw [intervalIntegral.integral_const_mul]
    exact div_mul_cancel₀ _ hm.ne'

def profile (N : ℕ) (b : ℝ → ℝ) (z : ℝ) :=
  b (wave (2*N+1) (arccos z))*gridW (N/2) (arccos z)/sin (arccos z)

variable {b : ℝ → ℝ} {B : ℝ}

lemma Window.off (h : Window b B) (N : ℕ) {z : ℝ}
    (hz : wave (2*N+1) (arccos z) ∉ windowSet) :
    profile N b =ᶠ[𝓝 z] fun _ => 0 := by
  have ho : IsOpen (windowSetᶜ) := isClosed_Icc.isOpen_compl
  filter_upwards [((wave_cont (2*N+1)).comp continuous_arccos).continuousAt
    (ho.mem_nhds (show wave (2*N+1) (arccos z) ∈ windowSetᶜ from hz))] with x hx
  change wave (2*N+1) (arccos x) ∉ windowSet at hx
  simp [profile,h.van _ hx]

lemma active_sine {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) π)
    (hw : wave (2*N+1) t ∈ windowSet) :
    0 < sin t ∧ 1 ≤ 2*(2*N+1:ℝ)*sin t := by
  let k := 2*N+1
  have ha := sine_nat k t
  rw [abs_of_nonneg (sin_nonneg_of_mem_Icc ht)] at ha
  have he : 1/2 ≤ |sin (k*t)| := by
    change 3/4 ≤ cos (k*t) ∧ cos (k*t) ≤ 4/5 at hw
    nlinarith [sq_abs (sin (k*t)),abs_nonneg (sin (k*t)),sin_sq_add_cos_sq (k*t)]
  have hh : 1/2 ≤ (2*N+1:ℝ)*sin t := by simpa [k] using he.trans ha
  exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hh) (by positivity),by linarith⟩

lemma Window.profile_smooth (h : Window b B) (N : ℕ) : ContDiff ℝ ∞ (profile N b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : wave (2*N+1) (arccos z) ∈ windowSet
  · have hs := (active_sine ⟨arccos_nonneg _,arccos_le_pi _⟩ hz).1
    have ha : ContDiffAt ℝ ∞ arccos z :=
      contDiffAt_arccos (by intro e;rw [e,arccos_neg_one,sin_pi] at hs;exact lt_irrefl _ hs)
        (by intro e;rw [e,arccos_one,sin_zero] at hs;exact lt_irrefl _ hs)
    have hb := h.smooth
    have hw : ContDiff ℝ ∞ (gridW (N/2)) := (gridW_smooth _).of_le le_top
    unfold profile wave
    refine ContDiffAt.div ?_ ?_ hs.ne' <;> fun_prop
  · exact contDiffAt_const.congr_of_eventuallyEq (h.off N hz)

lemma Window.identity (h : Window b B) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) π) :
    profile N b (cos t) * sin t = b (wave (2*N+1) t)*gridW (N/2) t := by
  unfold profile
  rw [arccos_cos ht.1 ht.2]
  by_cases hw : wave (2*N+1) t ∈ windowSet
  · exact div_mul_cancel₀ _ (active_sine ht hw).1.ne'
  · simp [h.van _ hw]

lemma Window.nn_profile (h : Window b B) (N : ℕ) (z : ℝ) : 0 ≤ profile N b z := by
  have hw := gridW_lower (N/2) (arccos z)
  exact div_nonneg (mul_nonneg (h.nn _) ((by positivity : (0:ℝ) ≤ 1/(2*(↑(N/2):ℝ)+1)).trans hw))
    (sin_nonneg_of_mem_Icc ⟨arccos_nonneg _,arccos_le_pi _⟩)

private def angleWeight (N : ℕ) (b : ℝ → ℝ) (t : ℝ) :=
  b (wave (2*N+1) t)*gridW (N/2) t/sin t

private lemma angle_estimate (h : Window b B) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) π)
    (hu : wave (2*N+1) t ∈ windowSet) :
    angleWeight N b t ≤ 16*B ∧
    ∃ d : ℝ, HasDerivAt (angleWeight N b) d t ∧ |d| ≤ 52*B*(2*N+1:ℝ) := by
  let K := 2*N+1
  let m := N/2
  have hB := h.pos
  have hk : (K:ℝ) = 2*N+1 := by unfold K; push_cast; rfl
  have hk' : (0:ℝ) < K := by rw [hk]; positivity
  obtain ⟨hs,hs'⟩ := active_sine ht hu
  have hW : |gridW m t| ≤ 16*sin t := by
    rw [abs_of_nonneg ((by positivity : (0:ℝ) ≤ 1/(2*m+1:ℝ)).trans (gridW_lower m t))]
    exact gridW_upper hs hs'
  obtain ⟨hb,hd⟩ := h.bound (wave K t) (abs_cos_le_one _)
  have h0 : |b (wave K t)*gridW m t| ≤ B*(16*sin t) := by
    rw [abs_mul]; exact mul_le_mul hb hW (abs_nonneg _) hB.le
  constructor
  · apply (div_le_iff₀ hs).mpr
    exact (le_abs_self _).trans (h0.trans (by linarith))
  have hw : HasDerivAt (wave K) (-sin (K*t) * K) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (K:ℝ)).cos
  have hx := (((h.smooth.differentiable (by simp) (wave K t)).hasDerivAt.comp t hw).fun_mul
    (((gridW_smooth m).differentiable (by simp) t).hasDerivAt)).fun_div (hasDerivAt_sin t) hs.ne'
  refine ⟨_,hx,?_⟩
  have h1 : |deriv b (wave K t) * (-sin (K*t) * K) * gridW m t| ≤ B * K * (16*sin t) := by
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hk']
    exact mul_le_mul (mul_le_mul hd (mul_le_of_le_one_left hk'.le (abs_sin_le_one _))
      (by positivity) hB.le) hW (abs_nonneg _) (by positivity)
  have h2 : |b (wave K t)*deriv (gridW m) t| ≤ B * (4*K*sin t) := by
    rw [abs_mul]
    have hm : (m:ℝ) ≤ K := by exact_mod_cast (show m ≤ K by unfold m K;omega)
    have hh := gridW_deriv m t
    rw [abs_of_pos hs] at hh
    exact mul_le_mul hb (hh.trans (by gcongr)) (abs_nonneg _) hB.le
  have h3 := mul_le_of_le_one_right (abs_nonneg (b (wave K t)*gridW m t)) (abs_cos_le_one t)
  change |((deriv b (wave K t) * (-sin (K*t) * K) * gridW m t +
    b (wave K t)*deriv (gridW m) t) * sin t - b (wave K t)*gridW m t * cos t) / sin t^2| ≤ _
  rw [abs_div,abs_of_pos (sq_pos_of_pos hs),div_le_iff₀ (sq_pos_of_pos hs)]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hs,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add h1 h2)) hs.le) (h3.trans h0)).trans
  rw [hk]
  linarith [mul_le_mul_of_nonneg_left hs' (mul_nonneg hB.le hs.le)]

lemma Window.bounds (h : Window b B) (N : ℕ) (z : ℝ) :
    profile N b z ≤ 16*B ∧
    |deriv (profile N b) z| * sin (arccos z) ≤ 52*B*(2*N+1:ℝ) := by
  have hB := h.pos
  by_cases hw : wave (2*N+1) (arccos z) ∈ windowSet
  · have ht : arccos z ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
    obtain ⟨hc,d,hd,hu⟩ := angle_estimate h N ht hw
    have hs := (active_sine ht hw).1
    have ha := hasDerivAt_arccos (x := z)
      (by intro e;rw [e,arccos_neg_one,sin_pi] at hs;exact lt_irrefl _ hs)
      (by intro e;rw [e,arccos_one,sin_zero] at hs;exact lt_irrefl _ hs)
    refine ⟨hc,?_⟩
    change |deriv (angleWeight N b ∘ arccos) z| * _ ≤ _
    rw [(hd.comp z ha).deriv,← sin_arccos,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/sin (arccos z)),
      mul_assoc,div_mul_cancel₀ _ hs.ne',mul_one]
    exact hu
  · rw [(h.off N hw).deriv_eq,(h.off N hw).eq_of_nhds,deriv_const',abs_zero,zero_mul]
    constructor <;> positivity

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

lemma tangent_length (a x : X) : ‖tangent a.val x‖ = sin (angular a x) := by
  rw [angular,sin_arccos]
  have hh : ‖tangent a.val x‖^2 = 1 - proj a.val x ^ 2 := by
    rw [tangent,norm_sub_sq_real,unit_norm,norm_smul,unit_norm,
      real_inner_smul_right,Real.norm_eq_abs,mul_one,sq_abs]
    unfold proj;ring
  rw [← hh,sqrt_sq (norm_nonneg _)]

lemma angular_change (a x y : X) : |angular a x - angular a y| ≤ angular x y := by
  have h1 := arccos_nonneg (proj a.val x)
  have h2 := arccos_le_pi (proj a.val x)
  have h3 := arccos_nonneg (proj a.val y)
  have h4 := arccos_le_pi (proj a.val y)
  have hle : |angular a x - angular a y| ≤ π := by
    unfold angular; exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← arccos_cos (abs_nonneg _) hle,cos_abs,cos_sub]
  apply arccos_le_arccos
  have hc (z : X) : cos (angular a z) = proj a.val z :=
    cos_arccos (in_interval a z).1 (in_interval a z).2
  have hs (z : X) : sin (angular a z) = ‖tangent z.val a‖ := by
    rw [tangent_length];unfold angular proj;rw [real_inner_comm]
  rw [hc,hc,hs,hs]
  have hh := real_inner_le_norm (tangent x.val a) (tangent y.val a)
  simp only [tangent,proj,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm,real_inner_comm a.val x.val,
    real_inner_comm a.val y.val] at hh ⊢
  linarith

lemma phase_gap {N : ℕ} {s t : ℝ} (hs : wave (2*N+1) s ∈ windowSet)
    (ht : wave (2*N+1) (π-t) ∈ windowSet) :
    π/(2*(2*N+1:ℝ)) ≤ |s-t| := by
  let K := 2*N+1
  have hk : Odd K := ⟨N,by unfold K;omega⟩
  have he : wave K (π-t) = -cos (K*t) := by
    rw [wave,mul_sub,cos_nat_mul_pi_sub,hk.neg_one_pow,neg_one_mul]
  change wave K (π-t) ∈ windowSet at ht
  rw [he] at ht
  have h1 : 3/4 ≤ cos (K*s) := hs.1
  have h2 : 3/4 ≤ -cos (K*t) := ht.1
  have hneg : cos (K*(s-t)) < 0 := by
    rw [mul_sub,cos_sub]
    nlinarith [sin_sq_add_cos_sq (K*s),sin_sq_add_cos_sq (K*t),
      sq_nonneg (sin (K*s)-sin (K*t)),mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ -cos (K*t))]
  have hk' : (K:ℝ) = 2*N+1 := by unfold K; push_cast;rfl
  have hp : (0:ℝ) < K := by rw [hk'];positivity
  rw [← hk',div_le_iff₀ (by positivity)]
  by_contra! h
  have hx : |(K:ℝ)*(s-t)| ≤ π/2 := by rw [abs_mul,abs_of_pos hp]; linarith
  exact hneg.not_ge (cos_nonneg_of_mem_Icc (abs_le.mp hx))

def latitude (N : ℕ) (b : ℝ → ℝ) (a : X) (x : X) := profile N b (proj a.val x)

lemma Window.support_gap {b : ℝ → ℝ} {B : ℝ} (h : Window b B) (N : ℕ) (a : X) :
    ∀ x ∈ tsupport (latitude N b a), ∀ y ∈ tsupport (latitude N b a ∘ antipode),
      π/(2*(2*N+1:ℝ)) ≤ angular x y := by
  let s := {x | wave (2*N+1) (angular a x) ∈ windowSet}
  have hc : IsClosed s := isClosed_Icc.preimage
    ((wave_cont _).comp (continuous_arccos.comp (continuous_proj a.val)))
  have he : Function.support (latitude N b a) ⊆ s := by
    intro x hx
    by_contra hu
    exact hx ((h.off N hu).eq_of_nhds)
  intro x hx y hy
  have hx' := closure_minimal he hc hx
  have hy' : antipode y ∈ s := closure_minimal
    (t := antipode ⁻¹' s) (s := Function.support (latitude N b a ∘ antipode))
    (fun z hz => he (show antipode z ∈ Function.support (latitude N b a) from hz))
    (hc.preimage continuous_antipode) hy
  change wave (2*N+1) (angular a (antipode y)) ∈ windowSet at hy'
  rw [angular,proj_neg,arccos_neg] at hy'
  exact (phase_gap hx' hy').trans (angular_change a x y)
end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real Asymptotics
open scoped ContDiff

def latGrad (N : ℕ) (b : ℝ → ℝ) (a : X) (x : X) :=
  deriv (profile N b) (proj a.val x) • tangent a.val x

variable {b : ℝ → ℝ} {B : ℝ}

lemma Window.latitude_ok (h : Window b B) (N : ℕ) (a : X) :
    Smooth (latitude N b a) ∧ (∀ x, 0 ≤ latitude N b a x) ∧
    Admissible N (latitude N b a) (latGrad N b a) ∧ chi (areaLaw (latitude N b a)) = 0 := by
  let l := innerSL ℝ a.val
  have hf := h.profile_smooth N
  have hs : Smooth (latitude N b a) := ⟨profile N b ∘ l,hf.comp l.contDiff,fun _ => rfl⟩
  have hn : ∀ x, 0 ≤ latitude N b a x := fun _ => h.nn_profile N _
  have he := latitude_exact (N := N) h.smooth.continuous h.mass hf.continuous
    (fun _ ht => h.identity N ht)
  have hi : (∫ x, latitude N b a x ∂uniform) = 1 := by
    have ht := he _ (uni_const N 1)
    simp only [mul_one] at ht
    rw [show latitude N b a = fun x => profile N b (proj a.val x) from rfl,
      zonal_continuous a hf.continuous,ht]
    norm_num
  refine ⟨hs,hn,⟨?_,Eventually.of_forall hn,hi,axial_match a hf.continuous hn he⟩,?_⟩
  · apply sobolev_of_extension ((hf.comp l.contDiff).of_le (by simp))
    · exact ((hf.continuous_deriv (by simp)).comp (continuous_proj _)).smul (tangent_cont _)
    intro x v
    have hd := ((hf.differentiable (by simp) (l x.val)).hasDerivAt.comp_hasFDerivAt
      x.val l.hasFDerivAt).fderiv
    rw [hd,ContinuousLinearMap.smul_apply,smul_eq_mul,latGrad,real_inner_smul_left]
    change _ = deriv (profile N b) (proj a.val x) * ⟪a.val,tangent v x⟫
    rw [tangent,tangent,inner_sub_left,inner_sub_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_comm v x.val]
    unfold proj;ring
  rw [chi_areaLaw hs.cont.measurable hn hi]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : latitude N b a x = 0
  · simp [hx]
  by_cases hy : latitude N b a (antipode x) = 0
  · simp [hy]
  have hh := h.support_gap N a x (subset_closure hx) x (subset_closure hy)
  simp [angular,proj,real_inner_self_eq_norm_sq] at hh
  exact False.elim ((by positivity : (0:ℝ) < π/(2*(2*N+1:ℝ))).not_ge hh)

lemma Window.norms (h : Window b B) (N : ℕ) (a x : X) :
    |latitude N b a x| ≤ 104*B ∧ ‖latGrad N b a x‖ ≤ 104*B*(N+1:ℝ) := by
  obtain ⟨hp,hg⟩ := h.bounds N (proj a.val x)
  have hB := h.pos
  unfold latitude latGrad
  rw [abs_of_nonneg (h.nn_profile _ _),norm_smul,Real.norm_eq_abs,tangent_length,angular]
  constructor <;> linarith

lemma Window.energy_bound (h : Window b B) (N : ℕ) (a : X) :
    energy (latGrad N b a) ≤ (104*B)^2 * (N+1:ℝ)^2 := by
  have hg := (h.latitude_ok N a).2.2.1.sob.lg
  have hi : Integrable (fun x => ‖latGrad N b a x‖^2) uniform :=
    MemLp.integrable_norm_pow' (p := 2) (by simpa using hg)
  have ht := integral_mono hi (integrable_const ((104*B*(N+1:ℝ))^2))
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (h.norms N a x).2 2)
  simpa only [energy,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_pow] using ht


/-- Theorem 9.6. The window is independent of N. Pointwise norm
bounds are stated on the entire sphere and the distance uses closed supports. -/
theorem quadraticEnergy :
    ∃ c₁ c₂ c C : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < c ∧ 0 < C ∧
    ∀ N : ℕ, c₁*(N+1:ℝ)^2 ≤ sepEnergy N ∧ sepEnergy N ≤ c₂*(N+1:ℝ)^2 ∧
      ∃ (a : X) (f : ℝ → ℝ) (p : X → ℝ) (g : X → V),
        p = (fun x => f (proj a.val x)) ∧ Smooth p ∧ (∀ x, 0 ≤ p x) ∧
        Admissible N p g ∧ chi (areaLaw p) = 0 ∧
        (∀ x ∈ tsupport p, ∀ y ∈ tsupport (p ∘ antipode), c/(N+1:ℝ) ≤ angular x y) ∧
        (∀ x, |p x| ≤ C ∧ ‖g x‖ ≤ C*(N+1:ℝ)) ∧ energy g ≤ c₂*(N+1:ℝ)^2 := by
  obtain ⟨b,B,h⟩ := window_exists
  have hB := h.pos
  obtain ⟨a,_⟩ := (Eventually.of_forall (fun _ : X => True.intro) : ∀ᵐ _ ∂uniform, True).exists
  refine ⟨2,max 2 ((104*B)^2),π/4,104*B,by norm_num,le_max_left _ _,by positivity,by positivity,?_⟩
  intro N
  obtain ⟨hs,hn,ha,hz⟩ := h.latitude_ok N a
  have he := (h.energy_bound N a).trans
    (mul_le_mul_of_nonneg_right (le_max_right 2 _) (sq_nonneg _))
  have hb : BddBelow (sepSet N) := by
    refine ⟨2*lambdaStar N,?_⟩
    rintro E ⟨p,g,hp,h0,rfl⟩
    exact sep_admissible hp h0
  have hm : energy (latGrad N b a) ∈ sepSet N := ⟨_,_,ha,hz,rfl⟩
  refine ⟨quadraticLower N,(csInf_le hb hm).trans he,a,profile N b,_,_,rfl,hs,hn,
    ha,hz,?_,h.norms N a,he⟩
  intro x hx y hy
  apply le_trans _ (h.support_gap N a x hx y hy)
  field_simp
  linarith

theorem separation_order : sepEnergy =Θ[atTop] (fun N : ℕ => (N:ℝ)^2) := by
  obtain ⟨c₁,c₂,_,_,hc,hc',_,_,h⟩ := quadraticEnergy
  have ht := hc.trans_le hc'
  have he (N) : 0 ≤ sepEnergy N := (by positivity : 0 ≤ c₁*((N:ℝ)+1)^2).trans (h N).1
  constructor
  · apply IsBigO.of_bound (4*c₂)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (he N),Real.norm_of_nonneg (sq_nonneg _)]
    apply (h N).2.1.trans
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (N+1:ℝ)^2 ≤ 4*(N:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 ht.le]
  · apply IsBigO.of_bound 1
    filter_upwards with N
    rw [Real.norm_of_nonneg (he N),Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [quadraticLower N,Nat.cast_nonneg (α := ℝ) N]

end AntipodalAffinity
end
