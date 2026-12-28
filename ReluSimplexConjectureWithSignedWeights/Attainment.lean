/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Finite
public import ReluSimplexConjectureWithSignedWeights.Approximation

/-!
# Dimension obstruction and attainment

Below dimension p − 1 the second moment has a stronger lower bound than
the other even moments. Its excess pays for the entire off-diagonal
square-root deficit with a uniform positive margin.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Real Filter Topology
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n p d : ℕ} {x : Fin n → ℝ} {v : Fin n → Euc d}

theorem root_lower {ι : Type} [Fintype ι] {z : ι → ℝ} (w : ι → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ k : ℕ, 1 ≤ k → 0 ≤ ∑ i, w i * z i ^ k) :
    (∑ i, w i * z i) / 2 ≤ ∑ i, w i * (1 - Real.sqrt (1 - z i)) :=
  ge_of_tendsto (tendsto_finsetSum _ (fun i _ => (rootApprox_tendsto (hz i)).const_mul (w i)))
    (Eventually.of_forall fun n => weighted_root_lower n w hw)

theorem margin_algebra {p r : ℝ} (hp : 2 < p) (hr : 0 < r) (hr' : r < 1) :
    1 / (4 * π * p * (p-1) * (p-2)) * r^2 * (2*π) <
      r^2 * (1 / (p-2) - 1 / p) / 2 -
        (p-1) / p * (1 - √(1 - (r * (-1 / (p-1)))^2)) := by
  have ha : 0 < p-2 := by linarith
  have hb : 1 < p-1 := by linarith
  have hc : 0 < p-1 := by linarith
  have hd : 0 < p := by linarith
  have hl : -1 < r * (-1 / (p-1)) := by rw [← mul_div_assoc, lt_div_iff₀ hc]; linarith
  have hu : r * (-1 / (p-1)) < 0 := mul_neg_of_pos_of_neg hr (div_neg_of_neg_of_pos (by norm_num) hc)
  have hs : 1 - √(1 - (r * (-1 / (p-1)))^2) ≤ (r * (-1 / (p-1)))^2 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 - (r * (-1 / (p-1)))^2 by nlinarith)
    have hn := Real.sqrt_nonneg (1 - (r * (-1 / (p-1)))^2)
    nlinarith [sq_nonneg (r * (-1 / (p-1)))]
  refine lt_of_lt_of_le ?_ (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hs (div_nonneg hc.le hd.le)) _)
  field_simp
  nlinarith

theorem dimension_margin (hp : 3 ≤ p) (hd : d < p - 1) (hv : ∀ i, ‖v i‖ = 1)
    (hx : ∑ i, x i = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    simplexEnergy p + 1 / (4 * π * p * ((p:ℝ)-1) * ((p:ℝ)-2)) ≤ energy v x := by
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
  let c := 1 / (4 * π * p * ((p:ℝ)-1) * ((p:ℝ)-2))
  have hbound : c < ∑ i, w i * kernel (t i) := by
    apply radial_comparison w t ht h₀ h₁ c
    intro r hr hr'
    let W : I → ℝ := fun i => if i = some none then 0 else w i
    have he' (f : ℝ → ℝ) : (∑ i, W i * f (t i)) =
        (∑ i, ∑ j, x i * x j * f (inner ℝ (v i) (v j))) - f 1 / p := by
      dsimp only [I, W, w, t]
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]
      simp
      ring
    let z := fun i => (r * t i)^2
    have hz (i : I) : z i ∈ Set.Icc (0:ℝ) 1 := by
      have hl : -1 < r * t i := by nlinarith [(ht i).1]
      have hu : r * t i < 1 := by nlinarith [(ht i).2]
      exact ⟨sq_nonneg _, by unfold z; nlinarith⟩
    have hscale (k : ℕ) :
        (∑ i, W i * z i ^ k) = (r^2)^k * ∑ i, W i * (t i ^ 2)^k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold z; rw [mul_pow, mul_pow, mul_left_comm]
    have hw (k : ℕ) (_ : 1 ≤ k) : 0 ≤ ∑ i, W i * z i ^ k := by
      rw [hscale, he' (fun a => (a^2)^k), one_pow, one_pow]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr
        (even_moment k p (by omega) v x hv hx hpos))
    have hl := root_lower W hz hw
    have hlow := ambient_second (p-2) (by omega) (by omega) v x hv hx
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at hlow
    have hlin : r^2 * (1 / ((p:ℝ)-2) - 1 / p) / 2 ≤ ∑ i, W i * (1 - √(1 - z i)) := by
      refine le_trans ?_ hl
      have hsc := hscale 1
      simp only [pow_one] at hsc
      rw [hsc, he' (fun a => a^2), one_pow]
      gcongr
    refine (margin_algebra (by exact_mod_cast (show 2 < p by omega) : (2:ℝ) < p) hr hr').trans_le ?_
    rw [he (fun a => 1 - √(1 - (r*a)^2))]
    unfold z at hlin
    rw [he' (fun a => 1 - √(1 - (r*a)^2))] at hlin
    refine (sub_le_sub_right hlin _).trans ?_
    exact le_of_eq (by unfold s; ring)
  rw [he] at hbound
  rw [simplexEnergy, ite_eq_right (by omega)]
  exact (add_comm _ _).trans_le (lt_sub_iff_add_lt.mp hbound).le

/-- The dimension threshold for simplex existence and attainment among admissible
signed measures, including the one-point case. -/
theorem attainment (p d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d) :
    ((∃ u : Fin p → Euc d, Simplex u) ↔ p - 1 ≤ d) ∧
    ((∃ ν : SignedMeasure (Euc d), Admissible p ν ∧
      signedIntegral ν (fun u => signedIntegral ν (fun v => kernel (inner ℝ u v))) =
        simplexEnergy p) ↔ p - 1 ≤ d) := by
  refine ⟨simplex_iff_dimension hp hd, ?_, simplex_attains hp hd⟩
  rintro ⟨ρ,hρ,he⟩
  by_contra! h
  have h3 : 3 ≤ p := by omega
  have hl := transfer_bound hd ρ hρ _ (fun _ _ _ hv hx hc => dimension_margin h3 h hv hx hc)
  rw [he] at hl
  have h2 : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have ha : (0:ℝ) < p-1 := by linarith
  have hb : (0:ℝ) < p-2 := by linarith
  exact (lt_add_of_pos_right _ (by positivity)).not_ge hl

end ReLUSimplex
end
