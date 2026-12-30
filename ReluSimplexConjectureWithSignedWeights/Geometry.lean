/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Kernel

/-!
# Dimension and centering of regular simplices

For p ≥ 2, center the coordinate vectors in the sum-zero hyperplane and scale by
√(p/(p−1)) to obtain a unit simplex. For p = 1 take a unit vector.
The converse uses linear independence of the differences with a fixed vertex.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Module Submodule
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)

variable {p d : ℕ} {u : Fin p → Euc d}

theorem unit_self {v : Euc d} (h : ‖v‖ = 1) : inner ℝ v v = 1 := by
  rw [real_inner_self_eq_norm_sq, h, one_pow]

theorem unit_inner {v w : Euc d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    inner ℝ v w ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm v w
  rw [hv, hw, one_mul] at h
  exact abs_le.mp h

theorem Simplex.dimension (hu : Simplex u) : p - 1 ≤ d := by
  by_cases hp : p ≤ 1
  · omega
  obtain _ | m := p
  · omega
  have hlt := (angle_bounds (p := m + 1) (by omega)).2
  have hi : LinearIndependent ℝ (fun i : Fin m => u i.succ - u 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have he := congrArg (fun x => inner ℝ (u i.succ) x) hg
    simp only [inner_sum, real_inner_smul_right, inner_sub_right, inner_zero_right] at he
    rw [Finset.sum_eq_single i] at he
    · rw [unit_self (hu.1 i.succ), hu.2 _ _ i.succ_ne_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (sub_pos.mpr hlt).ne'
    · intro j _ hji
      rw [hu.2 _ _ (fun h => hji (Fin.succ_injective _ h.symm)), hu.2 _ _ i.succ_ne_zero,
        sub_self, mul_zero]
    · simp
  simpa using hi.fintype_card_le_finrank

/-- Transport the hyperplane to a subspace of the requested ambient dimension. -/
theorem embed_euclidean {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (h : finrank ℝ V ≤ d) : Nonempty (V →ₗᵢ[ℝ] Euc d) := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank ℝ V ≤ finrank ℝ (Euc d) by simpa)
  let e := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ f.range).reindex (finCongr
      (LinearMap.finrank_range_of_inj hf))).repr.symm
  exact ⟨f.range.subtypeₗᵢ.comp e.toLinearIsometry⟩

theorem simplex_exists (hp : 1 ≤ p) (hd : 1 ≤ d) (hpd : p - 1 ≤ d) :
    ∃ u : Fin p → Euc d, Simplex u := by
  by_cases h : p = 1
  · subst p
    exact ⟨fun _ => EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1, fun _ => by simp,
      fun i j h => False.elim (h (Subsingleton.elim _ _))⟩
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpos : (0 : ℝ) < p := by linarith
  let a : Euc p := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let e : Fin p → Euc p := fun i => EuclideanSpace.single i 1
  have ha : inner ℝ a a = p := by rw [PiLp.inner_apply]; simp [a]
  have he (i : Fin p) : inner ℝ (e i) a = 1 := by simp [e, a, EuclideanSpace.inner_single_left]
  have ha' : a ≠ 0 := by
    intro hz
    rw [hz, inner_zero_left] at ha
    exact hpos.ne ha
  let H := (ℝ ∙ a)ᗮ
  have hr : finrank ℝ H ≤ d := by
    have hdim := (ℝ ∙ a).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton ha', finrank_euclideanSpace_fin] at hdim
    unfold H
    omega
  obtain ⟨L⟩ := embed_euclidean hr
  let v : Fin p → H := fun i => ⟨e i - (p : ℝ)⁻¹ • a, by
    rw [show H = (ℝ ∙ a)ᗮ from rfl, mem_orthogonal_singleton_iff_inner_left,
      inner_sub_left, he, real_inner_smul_left, ha, inv_mul_cancel₀ hpos.ne', sub_self]⟩
  let r := Real.sqrt ((p : ℝ) / (p - 1))
  have hr2 : r ^ 2 = (p : ℝ) / (p - 1) :=
    Real.sq_sqrt (div_nonneg hpos.le (sub_nonneg.mpr hp'.le))
  let w := fun i => r • L (v i)
  have hw (i j : Fin p) : inner ℝ (w i) (w j) =
      (p : ℝ) / (p - 1) * ((if i = j then 1 else 0) - (p : ℝ)⁻¹) := by
    unfold w
    rw [real_inner_smul_left, real_inner_smul_right, L.inner_map_map, ← mul_assoc,
      ← sq, hr2]
    congr 1
    change inner ℝ (e i - (p : ℝ)⁻¹ • a) (e j - (p : ℝ)⁻¹ • a) = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right, he,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, ha,
      real_inner_comm (e j) a, he]
    have hij : inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
      simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]
    rw [hij, inv_mul_cancel₀ hpos.ne']
    ring
  have hsub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  refine ⟨w, fun i => ?_, fun i j hij => ?_⟩
  · have hsq : ‖w i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hw, ite_eq_left rfl]
      field_simp
    nlinarith [norm_nonneg (w i)]
  · rw [hw, ite_eq_right hij]
    field_simp
    ring

theorem simplex_iff_dimension (hp : 1 ≤ p) (hd : 1 ≤ d) :
    (∃ u : Fin p → Euc d, Simplex u) ↔ p - 1 ≤ d :=
  ⟨fun ⟨_, hu⟩ => hu.dimension, simplex_exists hp hd⟩

theorem Simplex.centered (hu : Simplex u) (hp : 2 ≤ p) : ∑ i, u i = 0 := by
  have ht : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h (i : Fin p) : inner ℝ (u i) (∑ j, u j) = 0 := by
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), unit_self (hu.1 i),
      Finset.sum_congr rfl (fun j hj => hu.2 i j (Finset.mem_erase.mp hj).1.symm),
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have : (0 : ℝ) < p - 1 := sub_pos.mpr ht
    field_simp
    ring
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [sum_inner]
  exact Finset.sum_eq_zero fun i _ => h i

end ReLUSimplex
end
