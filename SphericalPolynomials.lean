import AntipodalAffinity.Invisibility
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import AntipodalAffinity.Legendre

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

open scoped Pointwise

def turn (R : Space 3 ≃ₗᵢ[ℝ] Space 3) (x : Sphere 3) : Sphere 3 :=
  ⟨R x.val, by simp⟩

@[fun_prop] lemma turn_cont (R : Space 3 ≃ₗᵢ[ℝ] Space 3) : Continuous (turn R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

lemma turn_area (R : Space 3 ≃ₗᵢ[ℝ] Space 3) : uniform.map (turn R) = uniform := by
  ext s hs
  rw [Measure.map_apply (turn_cont R).measurable hs,uniform,Measure.smul_apply,
    Measure.smul_apply,area,Measure.toSphere_apply' _ ((turn_cont R).measurable hs),
    Measure.toSphere_apply' _ hs]
  have he : Ioo (0:ℝ) 1 • Subtype.val '' (turn R ⁻¹' s) =
      R ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' s) := by
    ext y
    constructor
    · rintro ⟨a,ha,_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨a,ha,_,⟨turn R z,hz,rfl⟩,(map_smul R a z.val).symm⟩
    · rintro ⟨a,ha,_,⟨z,hz,rfl⟩,hy⟩
      refine ⟨a,ha,_,⟨turn R.symm z,?_,rfl⟩,?_⟩
      · change turn R (turn R.symm z) ∈ s
        rwa [show turn R (turn R.symm z) = z from Subtype.ext (R.apply_symm_apply _)]
      · apply R.injective
        rw [map_smul,show R (turn R.symm z).val = z.val from R.apply_symm_apply _]
        exact hy
  have hem : MeasurableEmbedding R := R.toMeasurableEquiv.measurableEmbedding
  rw [he,← hem.map_apply, R.measurePreserving.map_eq]

lemma radial (x : Sphere 3) (m : ℕ) (v : Space 3) :
    (∫ y, proj v y ^ (2*m) ∂uniform) =
      (‖v‖^2)^m * ∫ y, proj x.val y ^ (2*m) ∂uniform := by
  let R := (Submodule.span ℝ {‖v‖ • x.val - v})ᗮ.reflection
  have he : R (‖v‖ • x.val) = v :=
    Submodule.reflection_sub (by simp [norm_smul])
  conv_lhs => rw [← turn_area R,integral_map (turn_cont R).measurable.aemeasurable
    ((continuous_proj v).pow _).aestronglyMeasurable]
  have h (y : Sphere 3) : proj v (turn R y) = ‖v‖ * proj x.val y := by
    change ⟪v,R y.val⟫ = _
    conv_lhs => lhs; rw [← he]
    rw [R.inner_map_map,real_inner_smul_left]; rfl
  simp only [h,mul_pow,integral_const_mul,pow_mul]

/-- Differentiate a finite polynomial under the integral by induction. -/
lemma moment_deriv (x v : Space 3) (n : ℕ) {f : Sphere 3 → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, f y * proj (x+s • v) y ^ (n+1) ∂uniform)
      (((n:ℝ)+1) * ∫ y, (f y * proj v y) * proj (x+t • v) y ^ n ∂uniform) t := by
  have he (s : ℝ) (y : Sphere 3) : proj (x+s • v) y = proj x y + s * proj v y := by
    simp [proj,inner_add_left,real_inner_smul_left]
  have hr (k : ℕ) (s : ℝ) (g : Sphere 3 → ℝ) (hg : Continuous g) :
      (∫ y, g y * proj (x+s • v) y ^ (k+1) ∂uniform) =
        (∫ y, (g y * proj x y) * proj (x+s • v) y ^ k ∂uniform) +
        s * (∫ y, (g y * proj v y) * proj (x+s • v) y ^ k ∂uniform) := by
    rw [← integral_const_mul,← integral_add (intCont uniform
      ((hg.mul (continuous_proj x)).mul ((continuous_proj _).pow k)))
      (intCont uniform (continuous_const.mul ((hg.mul (continuous_proj v)).mul
        ((continuous_proj _).pow k))))]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [he]; ring)
  induction n generalizing f with
  | zero =>
    simp only [hr 0 _ f hf,pow_zero,mul_one,Nat.cast_zero,zero_add,one_mul]
    simpa using ((hasDerivAt_id' t).mul_const (∫ y, f y * proj v y ∂uniform)).const_add
      (∫ y, f y * proj x y ∂uniform)
  | succ n ih =>
    have h1 := ih (hf.mul (continuous_proj x))
    have h2 := ih (hf.mul (continuous_proj v))
    simp only [hr (n+1) _ f hf]
    convert h1.fun_add ((hasDerivAt_id' t).fun_mul h2) using 1
    rw [hr n t _ (hf.mul (continuous_proj v))]
    simp only [show ∀ y, f y * proj x y * proj v y = f y * proj v y * proj x y by
      intro y; ring]
    push_cast
    ring


def axial (x : Sphere 3) (m : ℕ) := ∫ y, proj x.val y ^ (2*m) ∂uniform

lemma axial_step (x : Sphere 3) (m : ℕ) (v : Space 3) (hv : ‖v‖ = 1) :
    (2*m+1:ℝ)*(∫ y, proj v y ^ 2 * proj x.val y ^ (2*m) ∂uniform) =
      (1+2*m*proj v x ^ 2)*axial x (m+1) := by
  let a := proj v x
  let r (t : ℝ) := 1+2*a*t+t^2
  have hdr (t) : HasDerivAt r (2*(a+t)) t := by
    convert (((hasDerivAt_id' t).const_mul (2*a)).const_add 1).fun_add
      ((hasDerivAt_id' t).pow 2) using 1
    norm_num; ring
  have hd (t) : (∫ y, proj v y * proj (x.val+t • v) y ^ (2*m+1) ∂uniform) =
      (a+t)*r t^m*axial x (m+1) := by
    have h := moment_deriv x.val v (2*m+1) (continuous_const (y := (1:ℝ))) t
    simp only [one_mul, show 2*m+1+1 = 2*(m+1) by omega] at h
    simp only [radial x (m+1) (x.val + _ • v)] at h
    have he (s : ℝ) : ‖x.val+s • v‖^2 = r s := by
      rw [norm_add_sq_real,unit_norm,norm_smul,hv,real_inner_smul_right,real_inner_comm,
        Real.norm_eq_abs,mul_one,sq_abs]
      unfold r a proj; ring
    simp only [he] at h
    have ht := h.unique (((hdr t).pow (m+1)).mul_const (axial x (m+1)))
    simp only [Nat.add_sub_cancel] at ht
    push_cast at ht
    apply mul_left_cancel₀ (show (2*m+2:ℝ) ≠ 0 by positivity)
    unfold axial at *
    linear_combination ht
  have h := moment_deriv x.val v (2*m) (continuous_proj v) 0
  simp only [hd,zero_smul,add_zero,← sq] at h
  have he := h.unique ((((hasDerivAt_id' (0:ℝ)).const_add a).mul
    ((hdr 0).pow m)).mul_const (axial x (m+1)))
  simp only [Pi.pow_apply,show r 0 = 1 by simp [r],one_pow,add_zero,one_mul] at he
  push_cast at he
  unfold a at he
  linear_combination he

lemma axial_eq (x : Sphere 3) (m : ℕ) : (2*m+1:ℝ)*axial x m = 1 := by
  induction m with
  | zero => simp [axial]
  | succ m ih =>
    let B := EuclideanSpace.basisFun (Fin 3) ℝ
    have hs (y : Sphere 3) : ∑ i, proj (B i) y ^ 2 = 1 := by
      simpa [proj, Real.norm_eq_abs] using B.sum_sq_norm_inner_right y.val
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => axial_step x m (B i) (B.orthonormal.1 _))
    rw [← Finset.mul_sum,← integral_finset_sum _ (fun i _ => intCont uniform
      (((continuous_proj (B i)).pow 2).mul ((continuous_proj _).pow _))),
      ← Finset.sum_mul, Finset.sum_add_distrib,← Finset.mul_sum, hs] at he
    simp only [← Finset.sum_mul,hs,one_mul,mul_one,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
    change (2*m+1:ℝ)*axial x m = _ at he
    rw [ih] at he
    push_cast
    linarith

theorem zonal_power (x : Sphere 3) (n : ℕ) :
    (∫ y, proj x.val y ^ n ∂uniform) = (∫ z in (-1:ℝ)..1, z^n)/2 := by
  rw [integral_pow]
  rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · rw [← two_mul, pow_succ (-1:ℝ), pow_mul]
    change axial x m = _
    push_cast
    norm_num
    field_simp
    linarith [axial_eq x m]
  · have h := (show MeasurePreserving antipode uniform uniform from
      ⟨continuous_antipode.measurable,uniform_reverse⟩).integral_comp
        antiEquiv.measurableEmbedding (fun y => proj x.val y ^ (2*m+1))
    simp only [proj_neg, Odd.neg_pow (show Odd (2*m+1) from ⟨m,rfl⟩), integral_neg] at h
    rw [pow_succ (-1:ℝ),pow_succ (-1:ℝ),pow_mul]
    norm_num
    linarith

end AntipodalAffinity
end

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace AntipodalAffinity

variable {d : ℕ}

def uni (n : ℕ) := Submodule.span ℝ {f : ℝ → ℝ | ∃ i ≤ n, f = fun x => x^i}

variable {m n : ℕ} {f g : ℝ → ℝ}

lemma uni_mono (h : m ≤ n) : uni m ≤ uni n :=
  Submodule.span_mono fun _ ⟨i,hi,he⟩ => ⟨i,hi.trans h,he⟩

lemma uni_pow (h : m ≤ n) : (fun x : ℝ => x^m) ∈ uni n :=
  Submodule.subset_span ⟨m,h,rfl⟩

lemma uni_const (n : ℕ) (a : ℝ) : (fun _ : ℝ => a) ∈ uni n := by
  simpa [Pi.smul_def] using (uni n).smul_mem a (uni_pow (Nat.zero_le n))

lemma uni_id : (fun x : ℝ => x) ∈ uni 1 := by simpa using uni_pow (le_refl 1)

lemma uni_cont (h : f ∈ uni n) : Continuous f := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨i,_,rfl⟩ := h; exact continuous_id.pow _
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx => exact (continuous_const (y := r)).smul hx

lemma uni_mul (hf : f ∈ uni m) (hg : g ∈ uni n) : f*g ∈ uni (m+n) := by
  induction hf,hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    simpa only [pow_add,Pi.mul_def] using uni_pow (Nat.add_le_add hi hj)
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact (uni _).add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact (uni _).add_mem h k
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact (uni _).smul_mem r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact (uni _).smul_mem r h

lemma uni_leg (n : ℕ) : leg n ∈ uni n := by
  induction n using Nat.twoStepInduction with
  | zero => exact uni_const 0 1
  | one =>
    have he : leg 1 = (fun x => x) := by ext; simp [leg_succ,flux]
    rw [he]; exact uni_id
  | more n h₁ h₂ =>
    have he : leg (n+2) = (n+2:ℝ)⁻¹ •
        ((2*n+3:ℝ) • (leg (n+1) * (fun x => x)) - (n+1:ℝ) • leg n) := by
      ext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
      field_simp
      linear_combination bonnet n x
    rw [he]
    exact (uni _).smul_mem _ ((uni _).sub_mem ((uni _).smul_mem _ (uni_mul (m := n+1) (n := 1) h₂ uni_id))
      ((uni _).smul_mem _ (uni_mono (by omega : n ≤ n+2) h₁)))

lemma poly_mul {p q : Sphere 3 → ℝ} (hp : p ∈ polys m) (hq : q ∈ polys n) :
    p*q ∈ polys (m+n) := by
  induction hp,hq using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    let k : Exponent (m+n) := ⟨fun a => ⟨(i.val a).val+(j.val a).val,
      by have := (i.val a).isLt; have := (j.val a).isLt; omega⟩,
      by simp only [Finset.sum_add_distrib]; exact Nat.add_le_add i.property j.property⟩
    apply Submodule.subset_span
    exact ⟨k,by ext; simp [mon,k,pow_add,Finset.prod_mul_distrib]⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact (polys _).add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact (polys _).add_mem h k
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact (polys _).smul_mem r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact (polys _).smul_mem r h

lemma proj_mem (v : Space 3) : proj v ∈ polys 1 := by
  have he : proj v = ∑ i, v i • (fun y : Sphere 3 => y.val i) := by
    ext x
    simp [proj,PiLp.inner_apply,RCLike.inner_apply,Finset.sum_apply,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  let k : Exponent 1 := ⟨fun j => if i = j then 1 else 0,by simp [apply_ite Fin.val]⟩
  apply Submodule.subset_span
  exact ⟨k,by ext x; simp [mon,k,apply_ite Fin.val,pow_ite]⟩

lemma uni_proj (x : Sphere 3) (h : f ∈ uni n) :
    (fun y => f (proj x.val y)) ∈ polys n := by
  induction h using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i,hi,rfl⟩ := h
    have h1 (k : ℕ) : (fun y => proj x.val y ^ k) ∈ polys k := by
      induction k with
      | zero =>
        apply Submodule.subset_span
        exact ⟨⟨fun _ => 0,by simp⟩,by ext; simp [mon]⟩
      | succ k ih => simpa [pow_succ,Pi.mul_def] using poly_mul ih (proj_mem x.val)
    have h0 : (fun _ : Sphere 3 => (1:ℝ)) ∈ polys (n-i) :=
      Submodule.subset_span ⟨⟨fun _ => 0,by simp⟩,by ext; simp [mon]⟩
    simpa [Pi.mul_def,Nat.add_sub_of_le hi] using poly_mul (h1 i) h0
  | zero => exact (polys _).zero_mem
  | add _ _ _ _ h k => exact (polys _).add_mem h k
  | smul r _ _ h => exact (polys _).smul_mem r h

lemma zonal_poly (x : Sphere 3) (h : f ∈ uni n) :
    (∫ y, f (proj x.val y) ∂uniform) = (∫ z in (-1:ℝ)..1, f z)/2 := by
  induction h using Submodule.span_induction with
  | mem p h => obtain ⟨i,_,rfl⟩ := h; exact zonal_power x i
  | zero => simp
  | add p q hp hq h k =>
    simp only [Pi.add_apply]
    rw [integral_add (intCont uniform (poly_cont (uni_proj x hp)))
      (intCont uniform (poly_cont (uni_proj x hq))), intervalIntegral.integral_add
      ((uni_cont hp).intervalIntegrable _ _) ((uni_cont hq).intervalIntegrable _ _),h,k,add_div]
  | smul r _ _ h =>
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,
      intervalIntegral.integral_const_mul,h,mul_div_assoc]

end AntipodalAffinity
end
