/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Scalar estimates for the ReLU kernel

Strict support by affine functions on the closed correlation interval controls
the energy of a simplex as the vertex count changes.
-/

@[expose] public section

noncomputable section
namespace ReLUSimplex
open Real Set

theorem kernel_one : kernel 1 = 1 / 2 := by
  simp [kernel]
  field_simp [Real.pi_ne_zero]

theorem kernel_neg_one : kernel (-1) = 0 := by norm_num [kernel]

theorem continuous_kernel : Continuous kernel := by
  unfold kernel
  fun_prop

/-- Slope of the kernel, extended to the two endpoints by continuity. -/
def slopeK (t : ℝ) : ℝ := (π - arccos t) / (2 * π)

theorem kernel_deriv {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt kernel (slopeK t) t := by
  have h : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hi := hasDerivAt_id' t
  have ha := Real.hasDerivAt_arccos ht.1.ne' ht.2.ne
  have hh := ((((hi.pow 2).const_sub 1).sqrt h.ne').add
    (hi.mul (ha.const_sub π))).div_const (2 * π)
  convert hh using 1
  · rfl
  unfold slopeK
  have hs := Real.sqrt_pos.mpr h
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem slopeK_mono : StrictMonoOn slopeK (Icc (-1 : ℝ) 1) := by
  intro a ha b hb hab
  exact div_lt_div_of_pos_right (sub_lt_sub_left (strictAntiOn_arccos ha hb hab) _)
    (by positivity)

theorem slopeK_nonneg (t : ℝ) : 0 ≤ slopeK t :=
  div_nonneg (sub_nonneg.mpr (arccos_le_pi t)) (by positivity)

theorem kernel_secant {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    slopeK a * (b - a) < kernel b - kernel a ∧
    kernel b - kernel a < slopeK b * (b - a) := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope kernel slopeK hab
    continuous_kernel.continuousOn (fun z hz =>
      kernel_deriv ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩)
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp h]
  exact ⟨mul_lt_mul_of_pos_right (slopeK_mono ⟨ha, hab.le.trans hb⟩ ht' ht.1) (by linarith),
    mul_lt_mul_of_pos_right (slopeK_mono ht' ⟨ha.trans hab.le, hb⟩ ht.2) (by linarith)⟩

theorem kernel_support_strict {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hne : t ≠ s) :
    kernel s + slopeK s * (t - s) < kernel t := by
  rcases hne.lt_or_gt with h | h
  · linarith [(kernel_secant ht.1 hs.2 h).2]
  · linarith [(kernel_secant hs.1 ht.2 h).1]

theorem kernel_support {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    kernel s + slopeK s * (t - s) ≤ kernel t := by
  by_cases h : t = s
  · simp [h]
  exact (kernel_support_strict hs ht h).le

theorem kernel_strictMono : StrictMonoOn kernel (Icc (-1 : ℝ) 1) := by
  intro a ha b hb h
  exact sub_pos.mp (lt_of_le_of_lt (mul_nonneg (slopeK_nonneg a)
    (sub_nonneg.mpr h.le)) (kernel_secant ha.1 hb.2 h).1)

theorem kernel_range {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ kernel t ∧ kernel t ≤ 1 / 2 := by
  rw [← kernel_neg_one, ← kernel_one]
  exact ⟨kernel_strictMono.monotoneOn ⟨le_rfl, by norm_num⟩ ht ht.1,
    kernel_strictMono.monotoneOn ht ⟨by norm_num, le_rfl⟩ ht.2⟩

theorem angle_bounds {p : ℕ} (hp : 2 ≤ p) :
    -1 ≤ -1 / ((p : ℝ) - 1) ∧ -1 / ((p : ℝ) - 1) < 1 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  constructor
  · exact (le_div_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith)
  · exact (div_lt_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith)

theorem simplexEnergy_pos {p : ℕ} (hp : 1 ≤ p) : 0 < simplexEnergy p := by
  by_cases he : p = 1
  · simp [simplexEnergy, he]
  obtain ⟨hl, hr⟩ := angle_bounds (p := p) (by omega)
  have := (kernel_range ⟨hl, hr.le⟩).1
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [simplexEnergy, ite_eq_right he, kernel_one]
  have := sub_nonneg.mpr h
  positivity

/-- Write the simplex value using a supporting line and its diagonal gap.
For a fixed affine minorant, averaging its values on a centered simplex with the
exact diagonal correction leaves the count only in the denominator of that
correction. In the displayed identity the line itself passes through the
p-dependent contact point s. -/
theorem simplexEnergy_affine {p : ℕ} (hp : 2 ≤ p) (B : ℝ) :
    let s := -1 / ((p : ℝ) - 1)
    simplexEnergy p = kernel s - B*s + (kernel 1 - (kernel s + B*(1-s))) / p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (0 : ℝ) < p - 1 := by linarith
  have h₂ : (0 : ℝ) < p := by linarith
  dsimp
  rw [simplexEnergy, ite_eq_right (by omega)]
  field_simp
  ring

/-- Increasing the positive budget strictly lowers the simplex energy. -/
theorem strict_decrease (p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) :
    simplexEnergy q < simplexEnergy p := by
  have hq : 2 ≤ q := by omega
  let s := -1 / ((q : ℝ) - 1)
  let B := slopeK s
  obtain ⟨hl, hr⟩ := angle_bounds hq
  have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨hl, hr.le⟩
  have hgap : 0 < kernel 1 - (kernel s + B*(1-s)) :=
    sub_pos.mpr (kernel_support_strict hs ⟨by norm_num, le_rfl⟩ hr.ne')
  have hp' : (0 : ℝ) < p := by positivity
  have hlt := div_lt_div_of_pos_left hgap hp' (show (p : ℝ) < q by exact_mod_cast hpq)
  refine lt_of_lt_of_le ((simplexEnergy_affine hq B).trans_lt
    (add_lt_add_right hlt _)) ?_
  by_cases he : p = 1
  · rw [he, Nat.cast_one, div_one, show simplexEnergy 1 = kernel 1 from kernel_one.symm]
    dsimp [s]
    linarith [slopeK_nonneg s, show 0 ≤ B from slopeK_nonneg s]
  have h2 : 2 ≤ p := by omega
  obtain ⟨h1, h3⟩ := angle_bounds h2
  have ht := kernel_support hs ⟨h1, h3.le⟩
  rw [simplexEnergy_affine h2 B]
  have hn : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp)
  apply (mul_le_mul_iff_left₀ hp').mp
  rw [add_mul, add_mul, div_mul_cancel₀ _ hp'.ne', div_mul_cancel₀ _ hp'.ne']
  dsimp [B, s] at ht ⊢
  nlinarith [mul_nonneg hn (sub_nonneg.mpr ht)]

end ReLUSimplex
end
