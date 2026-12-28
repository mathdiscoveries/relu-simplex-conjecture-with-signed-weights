/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Moments

/-!
# Projection onto the direction space of the positive affine hull

The common perpendicular component w costs energy in the first moment.
For each direction, the estimate retains a quadratic remainder in the
displacement of its inner product with w. This absorbs the error when a
supporting affine function is squared in the next feature space.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Module Submodule
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {d n p : ℕ} {v : Fin n → Euc d} {x : Fin n → ℝ}

theorem projection_remainder (H : Submodule ℝ (Euc d)) {w u : Euc d} (hw : w ∈ Hᗮ)
    (hw1 : ‖w‖ ≤ 1) (hu : ‖u‖ = 1) :
    let δ := ‖w‖^2 - inner ℝ w u
    ‖H.orthogonalProjectionOnto u‖^2 ≤ 1-‖w‖^2 + 2*δ - δ^2 := by
  let z := u - H.starProjection u
  have he : inner ℝ w z = inner ℝ w u := by
    have hh : inner ℝ w (H.starProjection u) = 0 :=
      (Submodule.mem_orthogonal' H w).mp hw _ (H.starProjection_apply_mem u)
    rw [show z = u - H.starProjection u from rfl, inner_sub_right, hh, sub_zero]
  have hl : (inner ℝ w (w-z))^2 ≤ ‖w-z‖^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw1)
  rw [inner_sub_right, he, real_inner_self_eq_norm_sq, norm_sub_sq_real, he] at hl
  have ht : ‖u‖^2 = ‖H.orthogonalProjectionOnto u‖^2 + ‖z‖^2 :=
    by
      have hh := H.norm_sq_eq_add_norm_sq_starProjection u
      rw [H.starProjection_orthogonal_val] at hh
      exact hh
  rw [hu] at ht
  dsimp only
  linarith

theorem affine_data (hp : 1 ≤ p) (hv : ∀ i, ‖v i‖ = 1)
    (hx : ∑ i, x i = 1) (hc : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    ∃ (P : EuclideanSpace ℝ (Fin d × Fin d)) (w : Euc d),
      ‖P‖^2 ≤ (p:ℝ)-1 ∧ ‖w‖ ≤ 1 ∧
      ∀ i, let δ := ‖w‖^2 - inner ℝ w (v i)
           let y := inner ℝ P (outer (v i))
           0 ≤ y ∧ y ≤ 1-‖w‖^2+2*δ-δ^2 ∧ (0 < x i → δ = 0 ∧ y = 1-‖w‖^2) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  let S := Finset.univ.filter (fun i => 0 < x i)
  let T := (S.erase j).image (fun i => v i - v j)
  let H := span ℝ (↑T : Set (Euc d))
  have hr : finrank ℝ H ≤ p-1 := by
    have hj' : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have hT : T.card ≤ p-1 := Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem hj']
      exact Nat.sub_le_sub_right hc _)
    exact (finrank_span_le_card (↑T : Set (Euc d))).trans (by simpa using hT)
  obtain ⟨P,hP,hProj⟩ := projection_test H
  let w := v j - H.starProjection (v j)
  have hw : w ∈ Hᗮ := H.sub_starProjection_mem_orthogonal _
  have hsplit (i : Fin n) : ‖H.orthogonalProjectionOnto (v i)‖^2 +
      ‖v i - H.starProjection (v i)‖^2 = 1 := by
    have hh := H.norm_sq_eq_add_norm_sq_starProjection (v i)
    rw [H.starProjection_orthogonal_val, hv, one_pow] at hh
    exact hh.symm
  have hw1 : ‖w‖ ≤ 1 := by
    unfold w
    nlinarith [hsplit j, sq_nonneg ‖H.orthogonalProjectionOnto (v j)‖]
  refine ⟨P,w,?_,hw1,fun i => ?_⟩
  · rw [hP, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp]
    exact_mod_cast hr
  dsimp only
  rw [hProj]
  refine ⟨sq_nonneg _, projection_remainder H hw hw1 (hv i), fun hi => ?_⟩
  have hmem : v i - v j ∈ H := by
    by_cases hij : i = j
    · rw [hij,sub_self]; exact H.zero_mem
    exact subset_span (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨hij,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,rfl⟩)
  have hδ : v i - H.starProjection (v i) = w := by
    have h := H.starProjection_eq_self_iff.mpr hmem
    rw [map_sub] at h
    calc
      _ = (v i-v j) - (H.starProjection (v i)-H.starProjection (v j)) + w := by unfold w; abel
      _ = w := by rw [h]; abel
  have hinner := H.starProjection_inner_eq_zero (v i) _ (H.starProjection_apply_mem (v i))
  rw [hδ] at hinner
  have hi' := hsplit i
  rw [hδ] at hi'
  constructor
  · have h : inner ℝ w w = inner ℝ w (v i) := by
      conv_lhs => rhs; rw [← hδ]
      rw [inner_sub_right, hinner, sub_zero]
    rw [← h, real_inner_self_eq_norm_sq, sub_self]
  · linarith

end ReLUSimplex
end
