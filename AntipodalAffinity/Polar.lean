import AntipodalAffinity.Quadratic

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real
open scoped Topology

def axis (i : Fin 3) : V := EuclideanSpace.basisFun (Fin 3) ℝ i
def north : X := ⟨axis 2,by simp [axis]⟩
def xyz (x y z : ℝ) : V := x • axis 0 + y • axis 1 + z • axis 2

@[simp] lemma xyz0 (x y z : ℝ) : xyz x y z 0 = x := by simp [xyz,axis]
@[simp] lemma xyz1 (x y z : ℝ) : xyz x y z 1 = y := by simp [xyz,axis]
@[simp] lemma xyz2 (x y z : ℝ) : xyz x y z 2 = z := by simp [xyz,axis]
@[simp] lemma pole_proj (x : X) : proj north.val x = x.val 2 := by
  exact EuclideanSpace.basisFun_inner (Fin 3) ℝ x.val 2

lemma xyz_ext {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma inner_xyz (x y : V) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]

def point (t u : ℝ) := xyz (sin t*cos u) (sin t*sin u) (cos t)
def polar (t u : ℝ) : X := ⟨point t u,by
  have hh : ‖point t u‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,inner_xyz]
    simp only [point,xyz0,xyz1,xyz2]
    linear_combination sin t^2 * sin_sq_add_cos_sq u + sin_sq_add_cos_sq t
  simp only [Metric.mem_sphere,dist_zero_right]
  nlinarith [norm_nonneg (point t u)]⟩

@[simp] lemma polar_val (t u : ℝ) : (polar t u).val = point t u := rfl
@[fun_prop] lemma point_cont {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => point (f x) (g x)) := by
  unfold point xyz;fun_prop
@[fun_prop] lemma polar_cont {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => polar (f x) (g x)) :=
  (point_cont hf hg).subtype_mk _

lemma polar_period (t : ℝ) : Function.Periodic (polar t) (2*π) := by
  intro u;apply Subtype.ext
  simp [point,sin_add_two_pi,cos_add_two_pi]

def azimuth (x : X) := Complex.arg (⟨x.val 0,x.val 1⟩ : ℂ)
def theta (x : X) := arccos (proj north.val x)

@[fun_prop] lemma theta_cont : Continuous theta := continuous_arccos.comp (continuous_proj _)

@[fun_prop] lemma azimuth_meas : Measurable azimuth := by
  have h0 (i : Fin 3) : Continuous (fun x : X => x.val i) :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hc : Continuous (fun x : X => (⟨x.val 0,x.val 1⟩ : ℂ)) := by
    rw [show (fun x : X => (⟨x.val 0,x.val 1⟩ : ℂ)) =
      fun x : X => (x.val 0:ℂ)+(x.val 1:ℂ)*Complex.I from
        funext fun x => (Complex.re_add_im ⟨x.val 0,x.val 1⟩).symm]
    exact (Complex.continuous_ofReal.comp (h0 0)).add
      ((Complex.continuous_ofReal.comp (h0 1)).mul continuous_const)
  exact Complex.measurable_arg.comp hc.measurable

lemma polar_back (x : X) : polar (theta x) (azimuth x) = x := by
  let z : ℂ := ⟨x.val 0,x.val 1⟩
  have hu := in_interval north x
  have hi : sin (arccos (proj north.val x)) = ‖z‖ := by
    rw [sin_arccos,pole_proj]
    have hh := real_inner_self_eq_norm_sq x.val
    rw [inner_xyz,unit_norm] at hh
    rw [show 1 - x.val 2 ^ 2 = ‖z‖^2 by
      rw [Complex.sq_norm,Complex.normSq_apply]; unfold z; dsimp;linarith]
    exact sqrt_sq (norm_nonneg _)
  change polar (arccos (proj north.val x)) z.arg = x
  apply Subtype.ext; apply xyz_ext
  · simp only [polar_val,point,xyz0,hi]
    change ‖z‖ * cos z.arg = z.re
    by_cases h : z = 0
    · simp [h]
    rw [Complex.cos_arg h,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  · simp only [polar_val,point,xyz1,hi]
    change ‖z‖ * sin z.arg = z.im
    by_cases h : z = 0
    · simp [h]
    rw [Complex.sin_arg,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  · rw [polar_val,point,xyz2,cos_arccos hu.1 hu.2,pole_proj]

lemma polar_onto (x : X) :
    ∃ u : ℝ, polar (arccos (proj north.val x)) u = x := ⟨_,polar_back x⟩

def rotateLin (s : ℝ) : V →ₗ[ℝ] V where
  toFun x := xyz (cos s * x 0 - sin s * x 1) (sin s * x 0 + cos s * x 1) (x 2)
  map_add' := by intros;apply xyz_ext <;> simp <;> ring
  map_smul' := by intros;apply xyz_ext <;> simp <;> ring

def rotate (s : ℝ) : V ≃ₗᵢ[ℝ] V :=
  ((rotateLin s).isometryOfInner (by
    intro x y
    rw [inner_xyz,inner_xyz]
    simp only [rotateLin,LinearMap.coe_mk,AddHom.coe_mk,xyz0,xyz1,xyz2]
    linear_combination (x 0*y 0+x 1*y 1)*sin_sq_add_cos_sq s)).toLinearIsometryEquiv rfl

lemma rotate_polar (s t u : ℝ) : turn (rotate s) (polar t u) = polar t (s+u) := by
  apply Subtype.ext
  change rotateLin s (point t u) = point t (s+u)
  apply xyz_ext <;> simp [point,rotateLin,cos_add,sin_add] <;> ring

@[fun_prop] lemma turn_joint : Continuous (fun p : ℝ × X => turn (rotate p.1) p.2) := by
  have hc (j : Fin 3) : Continuous (fun p : ℝ × X => p.2.val j) :=
    (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous.comp (continuous_subtype_val.comp continuous_snd)
  apply Continuous.subtype_mk
  change Continuous (fun p : ℝ × X => rotateLin p.1 p.2.val)
  simp only [rotateLin,LinearMap.coe_mk,AddHom.coe_mk,xyz]
  fun_prop


lemma shift_bounded {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hp : Function.Periodic f (2*π)) (s : ℝ) :
    (∫ t in (0:ℝ)..2*π, f (t+s)) = ∫ t in (0:ℝ)..2*π, f t := by
  have he : (∫ t in (0:ℝ)..s, f t) = ∫ t in (2*π)..(2*π+s), f t := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := s) f (2*π)
    simp only [hp _,zero_add] at h
    rwa [add_comm (2*π)]
  rw [intervalIntegral.integral_comp_add_right,zero_add]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hf 0 s) (hf s (2*π+s))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hf 0 (2*π)) (hf _ (2*π+s))
  linarith

/-- The normalized polar integral, obtained from rotational averaging
and the distribution of the height coordinate. -/
lemma polar_average {f : X → ℝ} {G : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : Continuous G)
    (hG : ∀ t ∈ Icc (0:ℝ) π, (∫ u in (0:ℝ)..2*π, f (polar t u)) = G t) :
    4*π * (∫ x, f x ∂uniform) = ∫ t in (0:ℝ)..π, G t * sin t := by
  obtain ⟨C,hC⟩ := hb
  have hi (x : X) : (∫ s in (0:ℝ)..2*π, f (turn (rotate s) x)) =
      G (arccos (proj north.val x)) := by
    obtain ⟨u,hu⟩ := polar_onto x
    let t := arccos (proj north.val x)
    have hc' : Continuous (polar t) := polar_cont continuous_const continuous_id
    have hb' (a b) : IntervalIntegrable (fun v => f (polar t v)) volume a b :=
      (intervalIntegrable_const (c := C)).mono_fun' (hf.comp hc'.measurable).aestronglyMeasurable
        (Eventually.of_forall fun _ => hC _)
    have hp : Function.Periodic (fun v => f (polar t v)) (2*π) :=
      fun v => congrArg f (polar_period t v)
    have h (s) : f (turn (rotate s) x) = f (polar t (s+u)) := by
      rw [← rotate_polar,show polar t u = x from hu]
    simp_rw [h]
    exact (shift_bounded hb' hp u).trans (hG t ⟨arccos_nonneg _,arccos_le_pi _⟩)
  have hh (s : ℝ) : (∫ x, f (turn (rotate s) x) ∂uniform) = ∫ x, f x ∂uniform := by
    rw [← integral_map (turn_cont _).measurable.aemeasurable hf.aestronglyMeasurable,turn_area]
  have hs : Integrable (fun p : ℝ × X => f (turn (rotate p.1) p.2))
      ((volume.restrict (Ioc 0 (2*π))).prod uniform) :=
    Integrable.of_bound (hf.comp turn_joint.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _)
  have he := integral_integral_swap (f := fun s x => f (turn (rotate s) x)) hs
  have hp : 0 < 2*π := by positivity
  simp only [hh,← intervalIntegral.integral_of_le hp.le,hi,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at he
  have hz := zonal_continuous north (show Continuous (fun z => G (arccos z))
    from hc.comp continuous_arccos)
  rw [cos_substitute (by fun_prop)] at hz
  have hh' : (∫ t in (0:ℝ)..π, G (arccos (cos t)) * sin t) =
      ∫ t in (0:ℝ)..π, G t * sin t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le pi_pos.le] at ht
    dsimp only
    rw [arccos_cos ht.1 ht.2]
  rw [hh'] at hz
  linarith

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

def merid (t u : ℝ) := xyz (cos t*cos u) (cos t*sin u) (-sin t)
def east (u : ℝ) := xyz (-sin u) (cos u) 0
def inward (u : ℝ) := xyz (-cos u) (-sin u) 0

@[fun_prop] lemma merid_cont {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => merid (f x) (g x)) := by
  unfold merid xyz;fun_prop
@[fun_prop] lemma east_cont : Continuous east := by unfold east xyz; fun_prop
@[fun_prop] lemma inward_cont : Continuous inward := by unfold inward xyz;fun_prop

lemma xyz_diff {x y z : ℝ → ℝ} {a b c t : ℝ} (hx : HasDerivAt x a t)
    (hy : HasDerivAt y b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => xyz (x s) (y s) (z s)) (xyz a b c) t :=
  ((hx.smul_const _).add (hy.smul_const _)).add (hz.smul_const _)

lemma point_t (t u : ℝ) : HasDerivAt (fun s => point s u) (merid t u) t :=
  xyz_diff ((hasDerivAt_sin t).mul_const _) ((hasDerivAt_sin t).mul_const _) (hasDerivAt_cos t)

lemma point_u (t u : ℝ) : HasDerivAt (point t) (sin t • east u) u := by
  convert xyz_diff ((hasDerivAt_cos u).const_mul (sin t))
    ((hasDerivAt_sin u).const_mul (sin t)) (hasDerivAt_const u (cos t)) using 1
  apply xyz_ext <;> simp [east]

lemma merid_t (t u : ℝ) : HasDerivAt (fun s => merid s u) (-point t u) t := by
  convert xyz_diff ((hasDerivAt_cos t).mul_const (cos u)) ((hasDerivAt_cos t).mul_const (sin u))
    (hasDerivAt_sin t).neg using 1
  apply xyz_ext <;> simp [point]

lemma east_u (u : ℝ) : HasDerivAt east (inward u) u :=
  xyz_diff (hasDerivAt_sin u).neg (hasDerivAt_cos u) (hasDerivAt_const _ _)

lemma frame_orth (t u : ℝ) :
    ⟪merid t u,merid t u⟫ = 1 ∧ ⟪east u,east u⟫ = 1 ∧ ⟪merid t u,east u⟫ = 0 ∧
    ⟪merid t u,point t u⟫ = 0 ∧ ⟪east u,point t u⟫ = 0 := by
  simp only [inner_xyz,merid,east,point,xyz0,xyz1,xyz2]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination cos t^2 * sin_sq_add_cos_sq u + sin_sq_add_cos_sq t
  · linear_combination sin_sq_add_cos_sq u
  · ring
  · linear_combination cos t*sin t * sin_sq_add_cos_sq u
  · ring

lemma frame_decomp (v : V) (t u : ℝ) :
    tangent v (polar t u) = ⟪merid t u,v⟫ • merid t u + ⟪east u,v⟫ • east u := by
  apply xyz_ext <;>
    simp [tangent,proj,inner_xyz,point,merid,east]
  · linear_combination -cos u * (cos u * v 0 + sin u * v 1) * sin_sq_add_cos_sq t -
      v 0 * sin_sq_add_cos_sq u
  · linear_combination -sin u * (cos u * v 0 + sin u * v 1) * sin_sq_add_cos_sq t -
      v 1 * sin_sq_add_cos_sq u
  · linear_combination -v 2 * sin_sq_add_cos_sq t

lemma frame_div (v : V) (t u : ℝ) :
    cos t*⟪merid t u,v⟫ + ⟪inward u,v⟫ = -sin t * proj v (polar t u) := by
  simp only [proj,polar_val,inner_xyz,point,merid,inward,xyz0,xyz1,xyz2]
  linear_combination (cos u*v 0+sin u*v 1) * sin_sq_add_cos_sq t

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

def startArc (m j : ℕ) := (j:ℝ)*stepAngle m
def endArc (m j : ℕ) := startArc m j + π/m
def wedges (m : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ Finset.range m, ∫ u in startArc m j..endArc m j, f u
def patches (m : ℕ) (F : ℝ → ℝ → ℝ) :=
  ∫ t in (0:ℝ)..π, wedges m (F t) * sin t

lemma end_ge {m : ℕ} (hm : 0 < m) (j : ℕ) : startArc m j ≤ endArc m j :=
  le_add_of_nonneg_right (by positivity)

lemma start_mul {m : ℕ} (hm : 0 < m) (j : ℕ) :
    m * startArc m j = (j:ℝ)*(2*π) := by unfold startArc stepAngle; field_simp
lemma end_mul {m : ℕ} (hm : 0 < m) (j : ℕ) :
    m * endArc m j = π + (j:ℝ)*(2*π) := by
  rw [endArc,mul_add,start_mul hm,mul_div_cancel₀ _ (by positivity),add_comm]

lemma wedge_split {m : ℕ} (hm : 0 < m) {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (he : ∀ u, f u = if 0 < sin (m*u) then g u else 0) :
    (∫ u in (0:ℝ)..2*π, f u) = wedges m g := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := startArc m) (n := m) (fun _ _ => hf _ _)
  rw [show startArc m 0 = 0 by simp [startArc],
    show startArc m m = 2*π by unfold startArc stepAngle;field_simp] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  have hp : 0 < (m:ℝ) := by positivity
  have hj : endArc m j ≤ startArc m (j+1) := by
    apply le_of_mul_le_mul_left _ hp
    rw [start_mul hm,end_mul hm,Nat.cast_succ];linarith [pi_pos]
  have h1 : (∫ u in startArc m j..endArc m j, f u) =
      ∫ u in startArc m j..endArc m j, g u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ endArc m j by rw [ae_iff]; simp] with u hu
    rw [uIoc_of_le (end_ge hm j)]
    intro hx
    rw [he,if_pos]
    rw [show (m:ℝ)*u = (m*u-j*(2*π)) + j*(2*π) by ring,sin_add_nat_mul_two_pi]
    exact sin_pos_of_pos_of_lt_pi
      (by linarith [mul_lt_mul_of_pos_left hx.1 hp,start_mul hm j])
      (by linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx.2 hu) hp,end_mul hm j])
  have h2 : (∫ u in endArc m j..startArc m (j+1), f u) = 0 := by
    rw [← intervalIntegral.integral_zero (a := endArc m j) (b := startArc m (j+1))]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hj] at hu
    rw [he,if_neg]
    have hh : m*u - j*(2*π) - π ∈ Icc (0:ℝ) π := by
      have h3 := start_mul hm (j+1)
      rw [Nat.cast_succ] at h3
      constructor <;> linarith [end_mul hm j,mul_le_mul_of_nonneg_left hu.1 hp.le,
        mul_le_mul_of_nonneg_left hu.2 hp.le]
    rw [show (m:ℝ)*u = (m*u-j*(2*π)-π+π) + j*(2*π) by ring,sin_add_nat_mul_two_pi,sin_add_pi]
    exact not_lt_of_ge (neg_nonpos.mpr (sin_nonneg_of_mem_Icc hh))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf _ (endArc m j)) (hf _ _),
    h1,h2,add_zero]

lemma wedges_cont (m : ℕ) {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t => wedges m (F t)) := by
  apply continuous_finset_sum
  exact fun j _ => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF
    continuous_const

lemma wedge_bound {E : Type} [NormedAddCommGroup E] {m : ℕ} {f : X → E}
  {F : ℝ → ℝ → E} (hF : Continuous (Function.uncurry F))
  (he : ∀ t ∈ Icc (0:ℝ) π, ∀ u, f (polar t u) = if 0 < sin (m*u) then F t u else 0) :
  ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := π)).prod (isCompact_Icc (a := 0) (b := 2*π))).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0,fun x => ?_⟩
  obtain ⟨u,hu⟩ := polar_onto x
  let t := arccos (proj north.val x)
  have ht : t ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  obtain ⟨k,hk⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) u 0 |>.exists
  have hh : x = polar t (u - k • (2*π)) := by
    rw [(polar_period t).sub_zsmul_eq]; exact hu.symm
  rw [hh,he t ht]
  split
  · exact (hC (t,u - k • (2*π)) ⟨ht,by simpa using Ico_subset_Icc_self hk⟩).trans (le_max_left _ _)
  · rw [norm_zero];exact le_max_right _ _

lemma wedge_polar {m : ℕ} (hm : 0 < m) {f : X → ℝ} (hf : Measurable f)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (he : ∀ t ∈ Icc (0:ℝ) π, ∀ u, f (polar t u) = if 0 < sin (m*u) then F t u else 0) :
    4*π*(∫ x, f x ∂uniform) = patches m F := by
  have hb := wedge_bound hF he
  apply polar_average hf hb (wedges_cont m hF)
  obtain ⟨C,hC⟩ := hb
  intro t ht
  have hc : Continuous (polar t) := polar_cont continuous_const continuous_id
  exact wedge_split hm (fun _ _ => (intervalIntegrable_const (c := C)).mono_fun'
    (hf.comp hc.measurable).aestronglyMeasurable (Eventually.of_forall fun x => hC _))
    (he t ht)

lemma wedge_section {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) (t : ℝ) :
    Continuous (F t) := hc.comp (continuous_const.prodMk continuous_id)

lemma swap_interval {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {a b : ℝ} (h : a ≤ b) :
    (∫ t in (0:ℝ)..π, ∫ u in a..b, F t u) =
      ∫ u in a..b, ∫ t in (0:ℝ)..π, F t u := by
  simp_rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le h]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    hF.continuousOn).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma wedges_add (m : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wedges m (fun t => f t + g t) = wedges m f + wedges m g := by
  unfold wedges
  simp_rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    Finset.sum_add_distrib]

lemma wedges_mul (m : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    wedges m (fun t => r * f t) = r * wedges m f := by
  unfold wedges
  simp_rw [intervalIntegral.integral_const_mul,Finset.mul_sum]

/-- Integration of a divergence over the positive half sectors. -/
lemma patches_zero {m : ℕ} (hm : 0 < m) {F D E : ℝ → ℝ → ℝ}
    (hd : Continuous (Function.uncurry D)) (he : Continuous (Function.uncurry E))
    (hf : ∀ t u, F t u * sin t = D t u + E t u)
    (ht : ∀ u, (∫ t in (0:ℝ)..π, D t u) = 0)
    (hu : ∀ t j, (∫ u in startArc m j..endArc m j, E t u) = 0) :
    patches m F = 0 := by
  have heq (t) : wedges m (F t) * sin t = wedges m (D t) := by
    have h0 : wedges m (E t) = 0 := Finset.sum_eq_zero fun j _ => hu t j
    rw [mul_comm,← wedges_mul,show (fun u => sin t*F t u) =
      (fun u => D t u + E t u) by ext u;rw [mul_comm,hf],
      wedges_add _ (wedge_section hd _) (wedge_section he _),h0,add_zero]
  unfold patches
  simp_rw [heq,wedges]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_eq_zero
    intro j _
    rw [swap_interval hd (end_ge hm j)]
    simp [ht]
  · intro j _
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hd
      continuous_const).intervalIntegrable _ _

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open Real

def sampleSum (N : ℕ) (f : ℝ → ℝ) :=
  gridSum (2*N+1) (fun t => gridW (N/2) t * f t)

lemma sample_add (N : ℕ) (f g : ℝ → ℝ) :
    sampleSum N (fun t => f t + g t) = sampleSum N f + sampleSum N g := by
  simp [sampleSum,gridSum,mul_add,Finset.sum_add_distrib]

lemma sample_smul (N : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    sampleSum N (fun t => r * f t) = r * sampleSum N f := by
  unfold sampleSum gridSum
  simp_rw [mul_left_comm (gridW _ _) r,← Finset.mul_sum]
  ring

lemma sample_power (N i j : ℕ) (hi : i+j ≤ N) :
    sampleSum N (fun t => cos t ^ i * wave j t) = arc (fun t => cos t ^ i * wave j t) := by
  induction i generalizing j with
  | zero =>
    simp only [pow_zero,one_mul]
    exact (grid_rule (K := 2*N+1) (by omega)).exact (by omega)
  | succ i ih =>
    have he : (fun t => cos t ^ (i+1) * wave j t) = fun t =>
        (1/2:ℝ) * (cos t ^ i * wave (1+j) t + cos t ^ i * wave (max 1 j-min 1 j) t) := by
      ext t
      rw [pow_succ,mul_assoc,show cos t = wave 1 t by simp [wave],wave_mul]
      simp [wave]; ring
    rw [he,sample_smul,sample_add,ih _ (by omega),ih _ (by omega)]
    unfold arc
    simp_rw [mul_assoc (1/2:ℝ),add_mul,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]

lemma sample_uni {N} {q} (hq : q ∈ uni N) :
    sampleSum N (fun t => q (cos t)) = arc (fun t => q (cos t)) := by
  induction hq using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i,hi,rfl⟩ := h
    simpa using sample_power N i 0 (by omega)
  | zero => simp [sampleSum,gridSum,arc]
  | add p q hp hq h k =>
    have h1 := uni_cont hp
    have h2 := uni_cont hq
    simp only [Pi.add_apply]
    rw [sample_add,h,k]
    unfold arc
    simp only [add_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  | smul r p _ h =>
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [sample_smul,h]
    unfold arc
    simp_rw [mul_assoc,intervalIntegral.integral_const_mul]

/-- The uniform latitude integral, with the poles interpreted by the same formula. -/
def ringInt (f : X → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..2*π, f (polar t u)

lemma ring_cont {f : X → ℝ} (hf : Continuous f) : Continuous (ringInt f) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t u => f (polar t u)) (by unfold Function.uncurry;fun_prop) continuous_const

lemma ring_add {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ringInt (f+g) = fun t => ringInt f t + ringInt g t := by
  ext t
  exact intervalIntegral.integral_add
    (Continuous.intervalIntegrable (show Continuous (fun u => f (polar t u)) by fun_prop) _ _)
    (Continuous.intervalIntegrable (show Continuous (fun u => g (polar t u)) by fun_prop) _ _)

lemma uni_complement (i : ℕ) : (fun z : ℝ => (1-z^2)^i) ∈ uni (2*i) := by
  induction i with
  | zero => simpa using uni_const 0 1
  | succ i h =>
    rw [Nat.mul_succ]
    simp_rw [pow_succ]
    exact uni_mul h ((uni 2).sub_mem (uni_const 2 1) (uni_pow le_rfl))

lemma ring_monomial {N : ℕ} (k : Exponent N) :
    ∃ q ∈ uni N, ringInt (mon k) = fun t => q (cos t) := by
  let i := (k.val 0).val
  let j := (k.val 1).val
  let r := (k.val 2).val
  let F u := cos u ^ i * sin u ^ j
  let A := ∫ u in (0:ℝ)..2*π, F u
  have he (t) : ringInt (mon k) t = A * (sin t ^ (i+j) * cos t ^ r) := by
    unfold ringInt A
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [F,i,j,r,mon,polar_val,point,Fin.prod_univ_three,xyz0,xyz1,xyz2]
    rw [mul_pow,mul_pow,pow_add];ring
  rcases Nat.even_or_odd (i+j) with ⟨l,hl⟩|h
  · rw [← two_mul] at hl
    have hk : 2*l+r ≤ N := by
      rw [← hl]
      have hh := k.property
      rw [Fin.sum_univ_three] at hh;exact hh
    refine ⟨_,(uni _).smul_mem A (uni_mono hk (uni_mul (uni_complement l) (uni_pow le_rfl))),?_⟩
    ext t
    rw [he,hl,pow_mul,show sin t^2 = 1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
    rfl
  · have hi : A = 0 := by
      have hc : Continuous F := by unfold F;fun_prop
      have hp : Function.Periodic F (2*π) := fun u => by simp [F]
      have hs (u) : F (u+π) = -F u := by
        unfold F
        rw [cos_add_pi,sin_add_pi,neg_pow (cos u),neg_pow (sin u)]
        have := h.neg_one_pow (α := ℝ)
        rw [pow_add] at this
        linear_combination (cos u^i * sin u^j)*this
      have hx := cycle_shift hc hp π
      simp_rw [hs,intervalIntegral.integral_neg] at hx
      unfold A;linarith
    exact ⟨_,uni_const _ 0,funext fun t => by simp [he,hi]⟩

lemma ring_poly {N : ℕ} {f : X → ℝ} (hf : f ∈ polys N) :
    ∃ q ∈ uni N, ringInt f = fun t => q (cos t) := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨k,rfl⟩ := h; exact ring_monomial k
  | zero => exact ⟨_,uni_const _ 0,by ext; simp [ringInt]⟩
  | add f g hf hg h k =>
    obtain ⟨p,hp,he⟩ := h
    obtain ⟨q,hq,he'⟩ := k
    exact ⟨_,(uni _).add_mem hp hq,by rw [ring_add (poly_cont hf) (poly_cont hg),he,he'];rfl⟩
  | smul r f _ h =>
    obtain ⟨p,hp,he⟩ := h
    refine ⟨_,(uni _).smul_mem r hp,?_⟩
    ext t
    simp only [ringInt,Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]
    exact congrArg (r * ·) (congrFun he t)

/-- Positive normalized latitude weights and exactness of the lifted grid.
The inner integral divided by 2π is the uniform latitude probability. -/
theorem latitude_grid (N : ℕ) :
    let K := 2*N+1
    let w j := gridW (N/2) (startArc K j) / K
    (∀ j, 0 < w j) ∧ (∑ j ∈ Finset.range K, w j) = 1 ∧
    ∀ f ∈ polys N, (∑ j ∈ Finset.range K, w j * (ringInt f (startArc K j)/(2*π))) =
      ∫ x, f x ∂uniform := by
  intro K w
  have hk : 0 < K := Nat.succ_pos _
  refine ⟨fun j => div_pos (lt_of_lt_of_le (by positivity) (gridW_lower _ _)) (by positivity),?_,?_⟩
  · unfold w startArc K
    rw [← Finset.sum_div]
    have he := grid_moment N 0 (Nat.zero_le N)
    simpa using he
  intro f hf
  obtain ⟨q,hq,h⟩ := ring_poly hf
  have hF := poly_cont hf
  have he := polar_average hF.measurable (by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact ⟨C,fun x => hC _ (mem_univ _)⟩) (ring_cont hF) (fun _ _ => rfl)
  change _ = arc (ringInt f) at he
  rw [h,← sample_uni hq] at he
  apply mul_left_cancel₀ (by positivity : (4:ℝ)*π ≠ 0)
  rw [he,h,Finset.mul_sum,sampleSum,gridSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change 4*π*(gridW (N/2) (j*stepAngle K)/K * (q (cos (j*stepAngle K))/(2*π))) =
    2/(K:ℝ)*(gridW (N/2) (j*stepAngle K)*q (cos (j*stepAngle K)))
  field_simp
  ring


/-- Localization of the smooth realization in the indicated latitude bands. -/
theorem grid_localization {b : ℝ → ℝ} {B : ℝ} (h : Window b B) (N : ℕ) (a : X) :
    let K := 2*N+1
    ∀ x ∈ tsupport (latitude N b a), ∃ j < K,
      |angular a x - folded K j| ≤ π/(4*K) := by
  intro K x hx
  let t := angular a x
  have ht : t ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have hk : 0 < K := Nat.succ_pos _
  have hp : (0:ℝ) < K := by positivity
  have hw : wave K t ∈ windowSet := by
    let s := {y | wave K (angular a y) ∈ windowSet}
    have hc : IsClosed s := isClosed_Icc.preimage
      ((wave_cont _).comp (continuous_arccos.comp (continuous_proj a.val)))
    exact closure_minimal (s := Function.support (latitude N b a)) (t := s)
      (fun y hy => by by_contra hu;exact hy ((h.off N hu).eq_of_nhds)) hc hx
  obtain ⟨i,hi⟩ := (existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) (K*t) (-π)).exists
  rw [zsmul_eq_mul] at hi
  have h1 : |K*t-i*(2*π)| ≤ π := abs_le.mpr ⟨hi.1,by linarith [hi.2]⟩
  have hh : |K*t-i*(2*π)| ≤ π/4 := by
    by_contra! hc
    have h2 := cos_lt_cos_of_nonneg_of_le_pi (by positivity) h1 hc
    rw [cos_abs,cos_sub_int_mul_two_pi,cos_pi_div_four] at h2
    change 3/4 ≤ cos (K*t) ∧ _ at hw
    nlinarith [hw.1,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hn : 0 ≤ i := by
    by_contra! hi'
    have hz : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    linarith [mul_nonneg hp.le ht.1,mul_le_mul_of_nonneg_right hz pi_pos.le,(abs_le.mp hh).2,pi_pos]
  have hn' : 2*i ≤ K := by
    by_contra! hi'
    have hz : (K:ℝ)+1 ≤ 2*i := by exact_mod_cast (show (K:ℤ)+1 ≤ 2*i by omega)
    linarith [mul_le_mul_of_nonneg_left ht.2 hp.le,mul_le_mul_of_nonneg_right hz pi_pos.le,
      (abs_le.mp hh).1,pi_pos]
  refine ⟨i.toNat,by omega,?_⟩
  rw [fold_low hk (by omega),← Int.cast_natCast,Int.toNat_of_nonneg hn]
  have he : (K:ℝ)*(t-i*stepAngle K) = K*t-i*(2*π) := by
    unfold stepAngle;field_simp
  rw [← he,abs_mul,abs_of_pos hp] at hh
  apply (le_div_iff₀ (by positivity)).mpr
  change |t - (i:ℝ)*stepAngle K| * _ ≤ _
  linarith

end AntipodalAffinity
end
