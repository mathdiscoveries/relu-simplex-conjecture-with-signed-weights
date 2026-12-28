/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.One
public import ReluSimplexConjectureWithSignedWeights.Moments
public import ReluSimplexConjectureWithSignedWeights.Comparison

/-!
# Strict comparison below the budget and the full-slot equality test

If fewer than p entries are positive, the projection bound dominates
every even simplex moment and strictly dominates the fourth for p ≥ 3.
For p = 2 the corresponding strict bound follows from the one-site case.
At exactly p slots the remaining case has only positive coefficients.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n p d : ℕ} {x : Fin n → ℝ} {v : Fin n → Euc d}

theorem simplex_even (hp : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    let s := -1 / ((p : ℝ) - 1)
    let a := (1 + ((p : ℝ)-1) * (s^2)^k) / p
    a ≤ 1 / ((p : ℝ)-1) ∧ (k = 2 → a < 1 / ((p : ℝ)-1)) := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0 : ℝ) < p := by linarith
  have hm : (1 : ℝ) < p-1 := by linarith
  have hm' : (0 : ℝ) < p-1 := by linarith
  let s := -1 / ((p : ℝ) - 1)
  have hs : -1 < s := (lt_div_iff₀ hm').mpr (by linarith)
  have hs' : s < 0 := div_neg_of_neg_of_pos (by norm_num) hm'
  have hsq : s^2 < 1 := by nlinarith
  have hid : (1 + ((p : ℝ)-1) * s^2) / p = 1 / ((p : ℝ)-1) := by
    unfold s
    field_simp
    ring
  dsimp only
  rw [← hid]
  constructor
  · have hb := pow_le_pow_of_le_one (sq_nonneg s) hsq.le hk
    rw [pow_one] at hb
    exact div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hb hm'.le) _) hp'.le
  · rintro rfl
    have hb : (s^2)^2 < s^2 := by nlinarith [sq_pos_of_neg hs']
    exact div_lt_div_of_pos_right
      (add_lt_add_right (mul_lt_mul_of_pos_left hb hm') _) hp'

theorem below_budget_large (hp : 3 ≤ p) (hv : ∀ i, ‖v i‖ = 1)
    (hx : ∑ i, x i = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card < p) :
    simplexEnergy p < energy v x := by
  let s := -1 / ((p : ℝ)-1)
  let I := Option (Option (Fin n × Fin n))
  let w : I → ℝ
    | none => -1 / p
    | some none => -((p : ℝ)-1) / p
    | some (some (i,j)) => x i * x j
  let t : I → ℝ
    | none => 1
    | some none => s
    | some (some (i,j)) => inner ℝ (v i) (v j)
  have hp' : (0 : ℝ) < p := by positivity
  have hm : (0 : ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have he (f : ℝ → ℝ) : (∑ i, w i * f (t i)) =
      (∑ i, ∑ j, x i * x j * f (inner ℝ (v i) (v j))) -
        (f 1 + ((p : ℝ)-1) * f s) / p := by
    dsimp only [I, w, t]
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]
    dsimp
    ring
  have ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro (_ | _ | ⟨i,j⟩)
    · exact ⟨by norm_num, le_rfl⟩
    · have hh := angle_bounds (p := p) (by omega)
      exact ⟨hh.1, hh.2.le⟩
    · exact unit_inner (hv i) (hv j)
  have h₀ : ∑ i, w i = 0 := by
    have hh := he (fun _ => 1)
    simp only [mul_one, ← Finset.mul_sum, hx] at hh
    rw [hh, add_sub_cancel, div_self hp'.ne', sub_self]
  have h₁ : 0 ≤ ∑ i, w i * t i := by
    rw [he (fun a => a), ← weighted_norm]
    have hs : 1 + ((p : ℝ)-1) * s = 0 := by unfold s; field_simp; ring
    rw [hs, zero_div, sub_zero]
    exact sq_nonneg _
  have hpow (k : ℕ) (hk : 1 ≤ k) :
      0 ≤ ∑ i, w i * (t i ^ 2)^k ∧ (k = 2 → 0 < ∑ i, w i * (t i ^ 2)^k) := by
    rw [he (fun a => (a^2)^k), one_pow, one_pow]
    have hlow := even_moment k (p-1) (by omega) v x hv hx (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hlow
    obtain ⟨ha, hb⟩ := simplex_even hp k hk
    exact ⟨sub_nonneg.mpr (ha.trans hlow), fun h => sub_pos.mpr ((hb h).trans_le hlow)⟩
  have hb := kernel_comparison w t ht h₀ h₁ (fun k hk => (hpow k hk).1)
    ((hpow 2 (by decide)).2 rfl)
  rw [he] at hb
  rw [simplexEnergy, ite_eq_right (by omega)]
  exact sub_pos.mp hb

theorem one_budget (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1)
    (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ 1) :
    simplexEnergy 1 ≤ energy v x ∧
    (energy v x = simplexEnergy 1 ↔ Extremal 1 (atoms v x)) := by
  simpa only [atoms_energy] using one_signed_bound hd _ (atoms_admissible hv hx hpos)

theorem below_budget (hp : 2 ≤ p) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1)
    (hx : ∑ i, x i = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card < p) :
    simplexEnergy p < energy v x := by
  by_cases h : p = 2
  · exact (strict_decrease 1 p le_rfl hp).trans_le (one_budget hd hv hx (by omega)).1
  exact below_budget_large (by omega) hv hx hpos

theorem full_slots (hp : 1 ≤ n) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1) :
    simplexEnergy n ≤ energy v x ∧
    (energy v x = simplexEnergy n ↔ (∀ i, x i = (n : ℝ)⁻¹) ∧ Simplex v) := by
  by_cases h : n = 1
  · subst n
    have hs : Simplex v := ⟨hv, fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
    have he : ∀ i, x i = ((1 : ℕ) : ℝ)⁻¹ := by
      intro i
      rw [Subsingleton.elim i 0]
      simpa using hx
    have hu := hs.uniform_energy hp
    rw [← funext he] at hu
    exact ⟨hu.ge, fun _ => ⟨he,hs⟩, fun _ => hu⟩
  by_cases hall : ∀ i, 0 < x i
  · obtain ⟨hl, he⟩ := positive_energy (by omega : 2 ≤ n) hv hx (fun i => (hall i).le)
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (slopeK_nonneg _) (sq_nonneg _))).trans hl, he⟩
  have hc : (Finset.univ.filter (fun i => 0 < x i)).card < n := by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    apply Finset.card_lt_card
    exact ⟨Finset.filter_subset _ _, fun hi =>
      hall fun i => (Finset.mem_filter.mp (hi (Finset.mem_univ i))).2⟩
  have hlt := below_budget (by omega : 2 ≤ n) hd hv hx hc
  exact ⟨hlt.le, fun hh => (hlt.ne' hh).elim, fun ⟨he,hu⟩ => by
    rw [funext he, hu.uniform_energy hp]⟩

end ReLUSimplex
end
