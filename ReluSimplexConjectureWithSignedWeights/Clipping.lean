/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Frame
public import Mathlib.Data.Fintype.Fin

/-!
# Scalar clipping and a feasible attaining list

Clipping projects the unconstrained mean onto the symmetric interval of radius
pB/M used for means aligned with μ. Opposite-sign feasible means can extend
farther. Padding a simplex with zero coefficients realizes
the projected mean and the predicted loss at every admissible budget.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real
open scoped ENNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p M d : ℕ} {B : ℝ≥0∞} {μ : ℝ}

theorem clipped_radius (M p : ℕ) (μ : ℝ) (hB : B ≠ ∞) :
    |clippedMean M p μ B| ≤ (p : ℝ) * B.toReal / M := by
  simp only [clippedMean, ite_eq_right hB]
  have h : 0 ≤ (p : ℝ) * B.toReal / M := by positivity
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clipped_ne_zero (hM : 1 ≤ M) (hp : 1 ≤ p) (hμ : μ ≠ 0) (hB : 0 < B) :
    clippedMean M p μ B ≠ 0 := by
  have hy : (1 / (2 * π)) * μ / simplexEnergy p ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) hμ) (simplexEnergy_pos hp).ne'
  unfold clippedMean
  dsimp only
  split
  · exact hy
  next hb =>
    have ht := ENNReal.toReal_pos hB.ne' hb
    have hr : 0 < (p : ℝ) * B.toReal / M := by positivity
    rcases hy.lt_or_gt with h|h
    · exact (max_lt (neg_neg_of_pos hr) (min_lt_of_right_lt h)).ne
    · exact (lt_max_of_lt_right (lt_min hr h)).ne'

theorem clipped_quadratic (M : ℕ) (hp : 1 ≤ p) (μ z : ℝ)
    (hz : B = ∞ ∨ |z| ≤ (p : ℝ) * B.toReal / M) :
    let b := clippedMean M p μ B
    simplexEnergy p * b^2 - 2 * (1 / (2 * π)) * μ * b + simplexEnergy p * (z-b)^2 ≤
      simplexEnergy p * z^2 - 2 * (1 / (2 * π)) * μ * z := by
  let b := clippedMean M p μ B
  let y := (1 / (2 * π)) * μ / simplexEnergy p
  let r := (p : ℝ) * B.toReal / M
  have he : (b-y) * (z-b) ≥ 0 := by
    by_cases h : B = ∞
    · simp [b, clippedMean, h, y]
    obtain ⟨hl,hu⟩ := abs_le.mp (hz.resolve_left h)
    have hb : b = max (-r) (min r y) := by simp [b, r, y, clippedMean, h]
    rw [hb]
    rcases le_total r y with hy | hy
    · have hr : 0 ≤ r := by unfold r; positivity
      rw [min_eq_left hy, max_eq_right (by linarith)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr hu)
    · rw [min_eq_right hy]
      rcases le_total (-r) y with hn|hn
      · rw [max_eq_right hn, sub_self, zero_mul]
      · rw [max_eq_left hn]
        exact mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hl)
  have h := simplexEnergy_pos hp
  have hh : simplexEnergy p * y = (1 / (2 * π)) * μ := mul_div_cancel₀ _ h.ne'
  have hm := mul_nonneg h.le he
  dsimp only
  unfold b at hm
  nlinarith [congrArg (fun a => a * z) hh, congrArg (fun a => a * clippedMean M p μ B) hh]

theorem extend_list {p M d : ℕ} (hpm : p ≤ M) (hd : 1 ≤ d)
    (u : Fin p → Euc d) (b : Fin p → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hb : InBox B b) (μ : ℝ) :
    ∃ (v : Fin M → Euc d) (x : Fin M → ℝ), (∀ i, ‖v i‖ = 1) ∧ InBox B x ∧
      (Finset.univ.filter (fun i => 0 < μ * x i)).card ≤ p ∧
      (∑ i, x i) = (∑ i, b i) ∧ energy v x = energy u b := by
  let e : Fin p ↪ Fin M := Fin.castLEEmb hpm
  let a := EuclideanSpace.single (⟨0,hd⟩ : Fin d) (1:ℝ)
  let v : Fin M → Euc d := fun i => if h : i.val < p then u ⟨i.val,h⟩ else a
  let x : Fin M → ℝ := fun i => if h : i.val < p then b ⟨i.val,h⟩ else 0
  have hv (i : Fin p) : v (e i) = u i := by simp [v,e]
  have hx (i : Fin p) : x (e i) = b i := by simp [x,e]
  have he (i : Fin M) (hi : i ∉ Finset.univ.map e) : x i = 0 := by
    have hn : ¬i.val < p := fun h => hi (Finset.mem_map.mpr ⟨⟨i.val,h⟩, Finset.mem_univ _, rfl⟩)
    simp [x,hn]
  have hsum (f : Fin M → ℝ) (hf : ∀ i, x i = 0 → f i = 0) :
      ∑ i, f i = ∑ i, f (e i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      (fun i _ hi => hf i (he i hi)), Finset.sum_map]
  refine ⟨v,x,?_,?_,?_,?_,?_⟩
  · intro i
    unfold v
    split
    · exact hu _
    · simp [a]
  · rcases hb with h|h
    · exact Or.inl h
    refine Or.inr (fun i => ?_)
    unfold x
    split
    · exact h _
    · simp
  · have hs : Finset.univ.filter (fun i => 0 < μ * x i) ⊆ Finset.univ.map e := by
      intro i hi
      by_contra hn
      simpa [he i hn] using (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hs).trans (by simp)
  · rw [hsum x (fun _ h => h)]
    simp_rw [hx]
  · unfold energy
    rw [hsum _ (fun i hi => by simp [hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum _ (fun j hj => by simp [hj])]
    simp only [hx, hv]

theorem clipped_value_attained (hM : 1 ≤ M) (hp : 1 ≤ p) (hpm : p ≤ M)
    (hd : 1 ≤ d) (hpd : p - 1 ≤ d) (C μ : ℝ) (B : ℝ≥0∞) :
    let z := clippedMean M p μ B
    ∃ (v : Fin M → Euc d) (b : Fin M → ℝ),
      ((∀ i, ‖v i‖ = 1) ∧ InBox B b ∧ (Finset.univ.filter (fun i => 0 < μ * b i)).card ≤ p) ∧
      limitLoss C μ v b = C - 2 * (1 / (2 * π)) * μ * z + simplexEnergy p * z ^ 2 := by
  intro z
  obtain ⟨u,hu⟩ := simplex_exists hp hd hpd
  let b := ((M:ℝ)*z) • (fun _ : Fin p => (p:ℝ)⁻¹)
  have h₁ : (0:ℝ) < M := by positivity
  have h₂ : (0:ℝ) < p := by positivity
  have hb : InBox B b := by
    by_cases h : B = ∞
    · exact Or.inl h
    refine Or.inr fun i => ?_
    change |(M:ℝ) * z * (p:ℝ)⁻¹| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos h₁, abs_of_pos (inv_pos.mpr h₂), ← div_eq_mul_inv,
      div_le_iff₀ h₂, mul_comm B.toReal]
    exact (le_div_iff₀' h₁).mp (clipped_radius M p μ h)
  obtain ⟨v,x,hv,hx,hc,hs,he⟩ := extend_list hpm hd u b hu.1 hb μ
  have hsum : (∑ i, b i) / M = z := by
    simp only [b, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨v,x,⟨hv,hx,hc⟩,?_⟩
  rw [limitLoss, hs, hsum, he, energy_scale, hu.uniform_energy hp]
  field_simp

end ReLUSimplex
end
