/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Curvature

/-!
# Tight frames and prescribed directions

The sum of rank-one projectors for a simplex in its minimal dimension
is a scalar identity. Extending a linear isometry allows the span of
the simplex to contain any prescribed subspace of dimension at most M−1.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Module Submodule
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {M N d : ℕ}

theorem Simplex.tight {u : Fin M → Euc (M-1)} (hu : Simplex u) (hM : 2 ≤ M)
    (v : Euc (M-1)) : ∑ i, inner ℝ v (u i)^2 = M/((M:ℝ)-1)*‖v‖^2 := by
  have h1 : 1 ≤ M := by omega
  have hm : (0:ℝ) < M-1 := sub_pos.mpr (by exact_mod_cast (show 1 < M from hM))
  obtain ⟨P,hP,h⟩ := projection_test (⊤ : Submodule ℝ (Euc (M-1)))
  rw [finrank_top,finrank_euclideanSpace_fin,Nat.cast_sub h1,Nat.cast_one] at hP
  have hi (z : Euc (M-1)) : inner ℝ P (outer z) = ‖z‖^2 := by
    rw [h,(⊤ : Submodule ℝ (Euc (M-1))).norm_orthogonalProjectionOnto_apply (mem_top)]
  let Y := ∑ i, outer (u i)
  have hy : inner ℝ Y Y = M*(M/((M:ℝ)-1)) := by
    have hh (i : Fin M) : ∑ j, inner ℝ (u i) (u j)^2 = M/((M:ℝ)-1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),unit_self (hu.1 i),
        Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x^2)
          (hu.2 i j (Finset.mem_erase.mp hj).1.symm)),Finset.sum_const,nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
        Nat.cast_sub h1,Nat.cast_one]
      field_simp; ring
    unfold Y
    rw [sum_inner]
    simp only [inner_sum,outer_inner,hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hiY : inner ℝ P Y = M := by simp [Y,inner_sum,hi,hu.1]
  have he : Y = (M/((M:ℝ)-1)) • P := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,hy,hiY,
      real_inner_comm P Y,hiY,real_inner_self_eq_norm_sq,hP]
    field_simp; ring
  have hh := congrArg (fun z => inner ℝ (outer v) z) he
  rw [real_inner_smul_right,real_inner_comm P (outer v),hi] at hh
  simpa only [Y,inner_sum,outer_inner] using hh

theorem prescribed_span (hM : 2 ≤ M) (hMd : M-1 ≤ d) (K : Submodule ℝ (Euc d))
    (hK : finrank ℝ K ≤ M-1) :
    ∃ u : Fin M → Euc d, Simplex u ∧
      ∀ v, M/((M:ℝ)-1)*‖K.orthogonalProjectionOnto v‖^2 ≤ ∑ i, inner ℝ v (u i)^2 := by
  obtain ⟨L⟩ := embed_euclidean hK
  obtain ⟨J⟩ := embed_euclidean (V := Euc (M-1)) (d := d) (by rw [finrank_euclideanSpace_fin]; exact hMd)
  let R := (J.comp L).extend
  let e := LinearIsometryEquiv.ofSurjective R
    (LinearMap.surjective_of_injective (f := R.toLinearMap) R.injective)
  let F := e.symm.toLinearIsometry.comp J
  have hF (z : K) : F (L z) = z := by
    apply e.injective
    change e (e.symm (J (L z))) = R z
    rw [e.apply_symm_apply]
    exact (LinearIsometry.extend_apply (J.comp L) z).symm
  obtain ⟨u,hu⟩ := simplex_exists (by omega : 1 ≤ M) (by omega : 1 ≤ M-1) le_rfl
  let D := LinearMap.range F.toLinearMap
  have hD : K ≤ D := fun z hz => ⟨L ⟨z,hz⟩,hF ⟨z,hz⟩⟩
  refine ⟨fun i => F (u i),⟨fun i => (F.norm_map _).trans (hu.1 i),fun i j hij =>
    (F.inner_map_map _ _).trans (hu.2 i j hij)⟩,fun v => ?_⟩
  obtain ⟨z,hz⟩ := D.starProjection_apply_mem v
  change F z = D.starProjection v at hz
  have hh (i) : inner ℝ v (F (u i)) = inner ℝ z (u i) := by
    have h := D.starProjection_inner_eq_zero v (F (u i)) ⟨u i,rfl⟩
    rw [inner_sub_left,← hz,F.inner_map_map] at h
    exact sub_eq_zero.mp h
  have hnorm : ‖K.orthogonalProjectionOnto v‖ ≤ ‖z‖ := by
    have he : K.starProjection (D.starProjection v) = K.starProjection v := by
      have h := D.sub_starProjection_mem_orthogonal v
      have hk := (Submodule.orthogonal_le hD) h
      rw [← K.starProjection_apply_eq_zero_iff, map_sub,sub_eq_zero] at hk
      exact hk.symm
    have h := K.norm_orthogonalProjectionOnto_apply_le (D.starProjection v)
    change ‖K.starProjection (D.starProjection v)‖ ≤ ‖D.starProjection v‖ at h
    rw [he,← hz,F.norm_map] at h
    exact h
  simp_rw [hh]
  rw [hu.tight hM]
  have hm : (0:ℝ) < M-1 := sub_pos.mpr (by exact_mod_cast (show 1 < M from hM))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)

end ReLUSimplex
end
