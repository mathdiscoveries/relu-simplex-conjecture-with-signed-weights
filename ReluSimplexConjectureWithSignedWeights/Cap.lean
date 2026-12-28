/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A tangent test for a pair of positive sites

In a plane with orthonormal axes e and f, the correlation of the feature
|⟪e,X⟫|/2 with a unit ReLU is bounded by a concave function of the absolute
f-coordinate. Tilting by a multiple of ⟪f,X⟫ places the maximum at both
positive sites. The certified value increases strictly with their common
f-coordinate on the half-open unit interval.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Set

/-- The evaluation of the absolute projection feature on the planar boundary
at vertical coordinate y in [0,1]. -/
def cap (y : ℝ) : ℝ := (y + √(1-y^2) * arccos y) / (2*π)

/-- Linear tilt used at a common coordinate s in [0,1). -/
def tilt (s : ℝ) : ℝ := s * arccos s / (π * √(1-s^2))

theorem cap_zero : cap 0 = 1/4 := by
  simp only [cap, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, sqrt_one, one_mul, zero_add, arccos_zero]
  field_simp
  norm_num

theorem tilt_zero : tilt 0 = 0 := by simp [tilt]

theorem cap_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt cap (-tilt x / 2) x := by
  have h : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hs := Real.sqrt_pos.mpr h
  have hi := hasDerivAt_id' x
  have ha := Real.hasDerivAt_arccos (by linarith [hx.1] : x ≠ -1) hx.2.ne
  have hh := (hi.add ((((hi.pow 2).const_sub 1).sqrt h.ne').mul ha)).div_const (2*π)
  convert hh using 1
  · rfl
  unfold tilt
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem tilt_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt tilt ((arccos x - x * √(1-x^2)) / (π * (√(1-x^2))^3)) x := by
  have h : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hs := Real.sqrt_pos.mpr h
  have hi := hasDerivAt_id' x
  have ha := Real.hasDerivAt_arccos (by linarith [hx.1] : x ≠ -1) hx.2.ne
  have hh := (hi.mul ha).div ((((hi.pow 2).const_sub 1).sqrt h.ne').const_mul π)
    (show π * √(1-x^2) ≠ 0 by positivity)
  convert hh using 1
  · rfl
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp
  norm_num
  nlinarith [congrArg (fun a => a * arccos x) (Real.sq_sqrt h.le)]

theorem tilt_deriv_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < (arccos x - x * √(1-x^2)) / (π * (√(1-x^2))^3) := by
  have h : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hs := Real.sqrt_pos.mpr h
  have ha := sin_lt (arccos_pos.mpr hx.2)
  rw [sin_arccos] at ha
  exact div_pos (sub_pos.mpr (by nlinarith [hx.2])) (by positivity)

theorem tilt_mono : StrictMonoOn tilt (Ico (0:ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ?_ ?_
  · intro x hx
    have h : 0 < 1 - x^2 := by nlinarith [hx.1,hx.2]
    unfold tilt
    exact ((continuous_id.mul continuous_arccos).continuousWithinAt).div
      (by fun_prop) (by positivity)
  · rw [interior_Ico]
    intro x hx
    rw [(tilt_deriv hx).deriv]
    exact tilt_deriv_pos hx

theorem tilt_lt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 2 * tilt x < x := by
  have h : 0 < 1 - x^2 := by nlinarith [hx.1,hx.2]
  have hs := Real.sqrt_pos.mpr h
  have ha := mul_lt_sin (arccos_pos.mpr hx.2) (arccos_lt_pi_div_two.mpr hx.1)
  rw [sin_arccos] at ha
  unfold tilt
  field_simp at ha ⊢
  nlinarith [mul_lt_mul_of_pos_left ha hx.1]

theorem tilt_gap {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    1/4 < 2 * (cap s + tilt s * s / 2) - (1/4 + (tilt s)^2) := by
  let F := fun y => 2 * cap y + tilt y * y - (tilt y)^2
  have hm : StrictMonoOn F (Ico (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · intro x hx
      have h : 0 < 1 - x^2 := by nlinarith [hx.1,hx.2]
      have hc : ContinuousWithinAt tilt (Ico (0:ℝ) 1) x := by
        unfold tilt
        exact ((continuous_id.mul continuous_arccos).continuousWithinAt).div
          (by fun_prop) (by positivity)
      exact ((show ContinuousWithinAt (fun y => 2 * cap y) (Ico (0:ℝ) 1) x by
        unfold cap; fun_prop).add (hc.mul continuousWithinAt_id)).sub (hc.pow 2)
    · rw [interior_Ico]
      intro x hx
      have hd := tilt_deriv hx
      have hh := (((cap_deriv hx).const_mul 2).add (hd.mul (hasDerivAt_id' x))).sub (hd.pow 2)
      unfold F
      erw [hh.deriv]
      norm_num
      linarith [mul_pos (tilt_deriv_pos hx) (sub_pos.mpr (tilt_lt hx))]
  have he := hm ⟨le_rfl, zero_lt_one⟩ ⟨hs.1.le, hs.2⟩ hs.1
  simp only [F, cap_zero, tilt_zero] at he
  linarith

theorem cap_support {s y : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    cap y + tilt s * y / 2 ≤ cap s + tilt s * s / 2 := by
  have hc : Continuous cap := by unfold cap; fun_prop
  have hsec (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
      ∃ x ∈ Ioo a b, -tilt x / 2 * (b-a) = cap b - cap a := by
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope cap (fun x => -tilt x / 2)
      hab hc.continuousOn (fun x hx => cap_deriv ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩)
    exact ⟨x,hx,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩
  rcases lt_trichotomy y s with h|h|h
  · obtain ⟨x,hx,he⟩ := hsec _ _ hy.1 hs.2.le h
    have ht := tilt_mono ⟨hy.1.trans hx.1.le,hx.2.trans hs.2⟩ hs hx.2
    linarith [mul_lt_mul_of_pos_right ht (sub_pos.mpr h)]
  · rw [h]
  · obtain ⟨x,hx,he⟩ := hsec _ _ hs.1 hy.2 h
    have ht := tilt_mono hs ⟨hs.1.trans hx.1.le,hx.2.trans_le hy.2⟩ hx.1
    linarith [mul_lt_mul_of_pos_right ht (sub_pos.mpr h)]

theorem cap_boundary {x y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hxy : x^2 + y^2 = 1) :
    (kernel x + kernel (-x)) / 2 = cap y := by
  have hpos : 0 ≤ 1 - y^2 := by nlinarith
  have he : |x| = √(1-y^2) := by rw [show 1-y^2 = x^2 by linarith, sqrt_sq_eq_abs]
  have ha : arccos |x| = π/2 - arccos y := by
    rw [he, arccos_eq_pi_div_two_sub_arcsin, ← arccos_eq_arcsin hy.1]
  have hb : kernel x + kernel (-x) = kernel |x| + kernel (-|x|) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_neg, add_comm]
  rw [hb]
  unfold kernel cap
  rw [arccos_neg, ha, neg_sq, sq_abs, show 1-x^2 = y^2 by linarith, sqrt_sq hy.1, he]
  ring

theorem cap_disk {x y : ℝ} (hxy : x^2 + y^2 ≤ 1) :
    (kernel x + kernel (-x)) / 2 ≤ cap |y| := by
  let a := √(1-y^2)
  have ha : 0 ≤ a := sqrt_nonneg _
  have hsq : a^2 = 1-y^2 := sq_sqrt (by nlinarith)
  have ha' : a ≤ 1 := by nlinarith
  have hl : -a ≤ x := by nlinarith
  have hu : x ≤ a := by nlinarith
  have h1 : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 : -x ∈ Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : a ∈ Icc (-1:ℝ) 1 := ⟨by linarith,ha'⟩
  have hn : -a ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hy : |y| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _, by nlinarith [sq_abs y]⟩
  rw [← cap_boundary (x := a) hy (by rw [sq_abs]; linarith)]
  rcases le_total 0 x with h|h
  · have hm := slopeK_mono.monotoneOn h2 h1 (by linarith)
    linarith [kernel_support h1 hp, kernel_support h2 hn,
      mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu)]
  · have hm := slopeK_mono.monotoneOn h1 h2 (by linarith)
    linarith [kernel_support h2 hp, kernel_support h1 hn,
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ a + x by linarith)]

theorem disk_support {x y s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hxy : x^2 + y^2 ≤ 1) :
    (kernel x + kernel (-x)) / 2 + tilt s * y / 2 ≤ cap s + tilt s * s / 2 := by
  have hy : |y| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _, by nlinarith [sq_abs y]⟩
  have hn : 0 ≤ tilt s := tilt_zero ▸ tilt_mono.monotoneOn ⟨le_rfl,zero_lt_one⟩ hs hs.1
  exact (add_le_add (cap_disk hxy) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self y) hn) (by norm_num))).trans (cap_support hs hy)

end ReLUSimplex
end
