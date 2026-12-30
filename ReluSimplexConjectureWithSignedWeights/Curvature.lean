/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Network

/-!
# Uniform estimates for the even remainder and two-site kernels

A quadratic comparison near zero controls the contribution beyond the
constant and linear terms. The cubic bounds at the antipodal endpoint
are in the half-length of the sum of the directions.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Set

/-- The uncentered product moment of two ReLUs with independent standard Gaussian inputs. -/
def base : ℝ := 1/(2*π)

/-- The even remainder after subtracting the constant and linear terms. -/
def remK (t : ℝ) := kernel t - base - t/4

theorem kernel_zero : kernel 0 = base := by simp [kernel,base]

theorem base_range : 1/8 ≤ base ∧ base ≤ 1/6 := by
  unfold base
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith [pi_lt_four])
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [pi_gt_three])

theorem arcsin_scale {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t/π ≤ arcsin t/π ∧ arcsin t/π ≤ t/2 := by
  have h := arcsin_nonneg.mpr ht.1
  have he := sin_arcsin (by linarith [ht.1] : -1 ≤ t) ht.2
  have ha := mul_le_sin h (arcsin_le_pi_div_two t)
  rw [he] at ha
  exact ⟨div_le_div_of_nonneg_right (he.symm.trans_le (sin_le h)) pi_pos.le,by
    rw [div_mul_eq_mul_div,mul_div_assoc] at ha; linarith⟩

theorem deriv_order {f g f' g' : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 ≤ g 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' x) x ∧ HasDerivAt g (g' x) x ∧ f' x ≤ g' x)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ g t := by
  rcases ht.1.eq_or_lt with h|h
  · rwa [← h]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x => g x - f x)
    (fun x => g' x - f' x) h (hg.sub hf).continuousOn (fun x hx =>
      have hh := hd x ⟨hx.1,hx.2.trans_le ht.2⟩
      hh.2.1.sub hh.1)
  have hh := hd x ⟨hx.1,hx.2.trans_le ht.2⟩
  rw [eq_div_iff (by linarith : t-(0:ℝ) ≠ 0)] at he
  linarith [mul_nonneg (sub_nonneg.mpr hh.2.2) (sub_nonneg.mpr h.le)]

theorem remK_neg (t : ℝ) : remK (-t) = remK t := by unfold remK; rw [kernel_reflect]; ring

theorem remK_bounds {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    t^2/(4*π) ≤ remK t ∧ remK t ≤ t^2/8 := by
  suffices ∀ x ∈ Icc (0:ℝ) 1, x^2/(4*π) ≤ remK x ∧ remK x ≤ x^2/8 by
    rcases le_total 0 t with h|h
    · exact this t ⟨h,ht.2⟩
    simpa only [neg_sq,remK_neg] using this (-t) ⟨neg_nonneg.mpr h,by linarith [ht.1]⟩
  have hc : Continuous remK := (continuous_kernel.sub continuous_const).sub
    (continuous_id.div_const _)
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt remK (arcsin x/π/2) x := by
    convert ((kernel_deriv (t := x) ⟨by linarith [hx.1],hx.2⟩).sub_const base).sub
      ((hasDerivAt_id' x).div_const 4) using 1
    · rfl
    rw [slopeK,arccos_eq_pi_div_two_sub_arcsin]
    field_simp; ring
  intro x hx
  have hq (z y : ℝ) : HasDerivAt (fun t => t^2/z) (2*y/z) y := by
    simpa using ((hasDerivAt_id' y).pow 2).div_const z
  constructor
  · exact deriv_order (by fun_prop) hc (by simp [remK,kernel_zero])
      (f' := fun y => 2*y/(4*π)) (g' := fun y => arcsin y/π/2)
      (fun y hy => ⟨hq _ _,hd y hy,by
        rw [show 2*y/(4*π) = y/π/2 by ring]
        linarith [(arcsin_scale (mem_Icc_of_Ioo hy)).1]⟩) hx
  exact deriv_order hc (by fun_prop) (by simp [remK,kernel_zero])
    (f' := fun y => arcsin y/π/2) (g' := fun y => 2*y/8)
    (fun y hy => ⟨hd y hy,hq _ _,by linarith [(arcsin_scale (mem_Icc_of_Ioo hy)).2]⟩) hx

theorem remK_range {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    t^2/16 ≤ remK t ∧ remK t ≤ t^2/8 :=
  ⟨(div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by linarith [pi_lt_four])).trans (remK_bounds ht).1,(remK_bounds ht).2⟩

theorem kernel_chord {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    kernel t ≤ (1+t)/4 := by
  have ha := kernel_support ht (t := -1) ⟨le_rfl,by norm_num⟩
  have hb := kernel_support ht (t := 1) ⟨by norm_num,le_rfl⟩
  rw [kernel_neg_one] at ha
  rw [kernel_one] at hb
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+t by linarith [ht.1])]

theorem kernel_cubic {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    4/(3*π)*u^3 ≤ kernel (2*u^2-1) ∧ kernel (2*u^2-1) ≤ 2/3*u^3 := by
  let f := fun x : ℝ => kernel (2*x^2-1)
  have hc : Continuous f := continuous_kernel.comp (by fun_prop : Continuous (fun x : ℝ => 2*x^2-1))
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f (4*x*(arcsin x/π)) x := by
    have h : 2*x^2-1 ∈ Ioo (-1:ℝ) 1 := ⟨by nlinarith [hx.1],by nlinarith [hx.1,hx.2]⟩
    have he : arccos (2*x^2-1) = 2*arccos x := by
      have hco : 2*x^2-1 = cos (2*arccos x) := by
        rw [cos_two_mul,cos_arccos (by linarith [hx.1]) hx.2.le]
      rw [hco,arccos_cos (by linarith [arccos_nonneg x])
        (by linarith [arccos_le_pi_div_two.mpr hx.1.le])]
    convert (kernel_deriv h).comp x ((((hasDerivAt_id' x).pow 2).const_mul 2).sub_const 1) using 1
    · rfl
    rw [slopeK,he,arccos_eq_pi_div_two_sub_arcsin]
    field_simp; ring
  have hq (z y : ℝ) : HasDerivAt (fun t => z*t^3) (3*z*y^2) y := by
    convert ((hasDerivAt_id' y).pow 3).const_mul z using 1
    ring
  have hz : f 0 = 0 := by simp [f,kernel_neg_one]
  constructor
  · exact deriv_order (by fun_prop) hc (by simp [hz])
      (f' := fun y => 3*(4/(3*π))*y^2) (g' := fun y => 4*y*(arcsin y/π))
      (fun y hy => ⟨hq _ _,hd y hy,by
        rw [show 3*(4/(3*π))*y^2 = 4*y*(y/π) by ring]
        exact mul_le_mul_of_nonneg_left (arcsin_scale (mem_Icc_of_Ioo hy)).1
          (mul_nonneg (by norm_num) hy.1.le)⟩) hu
  exact deriv_order hc (by fun_prop) (by simp [hz])
    (f' := fun y => 4*y*(arcsin y/π)) (g' := fun y => 3*(2/3)*y^2)
    (fun y hy => ⟨hd y hy,hq _ _,by
      linarith only [mul_le_mul_of_nonneg_left (arcsin_scale (mem_Icc_of_Ioo hy)).2
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hy.1.le)]⟩) hu

end ReLUSimplex
end
