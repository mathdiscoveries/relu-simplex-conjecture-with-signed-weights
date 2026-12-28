/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Geometry
public import ReluSimplexConjectureWithSignedWeights.Moments

/-!
# Orthogonal maps between lists with equal Gram matrices

Linear combinations of two lists with the same inner products have equal
norms, so matching the vectors defines an isometry on the span. It extends
to the whole space, and in particular relates any two regular simplices
with the same number of vertices.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Module
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ} {u u' : Fin p → Euc d}

theorem gram_congruent (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (u' i) (u' j)) :
    ∃ T : Euc d ≃ₗᵢ[ℝ] Euc d, ∀ i, T (u i) = u' i := by
  let U := Fintype.linearCombination ℝ u
  let U' := Fintype.linearCombination ℝ u'
  have hn (x : Fin p → ℝ) : ‖U' x‖ = ‖U x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [U, U', Fintype.linearCombination_apply, weighted_norm, h]
  obtain ⟨g,hg⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  have hg' (r : LinearMap.range U) : U (g r) = r := congrArg Subtype.val (LinearMap.congr_fun hg r)
  let L : LinearMap.range U →ₗᵢ[ℝ] Euc d := ⟨U'.comp g,fun r => by
    change ‖U' (g r)‖ = ‖r‖
    rw [hn, hg']
    rfl⟩
  refine ⟨LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective),fun i => ?_⟩
  have hi : U (Pi.single i 1) = u i := by
    simp [U, Fintype.linearCombination_apply, Pi.single_apply]
  have hi' : U' (Pi.single i 1) = u' i := by
    simp [U', Fintype.linearCombination_apply, Pi.single_apply]
  let r : LinearMap.range U := ⟨u i,⟨Pi.single i 1,hi⟩⟩
  change L.extend (r : Euc d) = u' i
  rw [LinearIsometry.extend_apply]
  change U' (g r) = u' i
  have h0 : ‖U' (g r - Pi.single i 1)‖ = 0 := by
    rw [hn, map_sub, hg', hi]
    simp [r]
  rw [map_sub, hi', norm_eq_zero, sub_eq_zero] at h0
  exact h0

theorem Simplex.congruent (hu : Simplex u) (hu' : Simplex u') :
    ∃ T : Euc d ≃ₗᵢ[ℝ] Euc d, ∀ i, T (u i) = u' i :=
  gram_congruent fun i j => by
    by_cases h : i = j
    · subst h
      rw [unit_self (hu.1 i), unit_self (hu'.1 i)]
    · rw [hu.2 i j h, hu'.2 i j h]

end ReLUSimplex
end
