/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Tight

/-!
# Finding a favorable simplex for a finite target

If the width is smaller than the ambient dimension, include the first M−1
sample directions in the span. Otherwise select M−1 coordinate directions
whose total sample energy is at least the proportional share.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Module Submodule
open scoped Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {M N d : ℕ} {w : Fin N → Euc d}

theorem subset_average {ι : Type} (f : ι → ℝ) (a : ℝ) (m : ℕ)
    (S : Finset ι) (hm : m ≤ S.card) (h : S.card*a ≤ ∑ i ∈ S, f i) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = m ∧ m*a ≤ ∑ i ∈ T, f i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hm.eq_or_lt with e|e
    · exact ⟨S,Finset.Subset.refl _,e.symm,e.symm ▸ h⟩
    by_cases h' : ∀ i ∈ S, a ≤ f i
    · obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq hm
      refine ⟨T,hT,hc,?_⟩
      simpa [hc] using Finset.sum_le_sum (s := T) (fun i hi => h' i (hT hi))
    push Not at h'
    obtain ⟨i,hi,hf⟩ := h'
    have he := Finset.card_erase_of_mem hi
    obtain ⟨T,hT,hc,ht⟩ := ih (S.erase i) (Finset.erase_ssubset hi) (by omega)
      (by rw [he,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one]
          linarith [Finset.add_sum_erase S f hi])
    exact ⟨T,hT.trans (Finset.erase_subset _ _),hc,ht⟩

theorem sample_space (hM : 2 ≤ M) (hN : M < N) (hd : M-1 ≤ d) (hw : ∀ i, ‖w i‖ = 1) :
    ∃ K : Submodule ℝ (Euc d), finrank ℝ K ≤ M-1 ∧
      ((M:ℝ)-1)*(N:ℝ)/(min d N : ℕ) ≤ ∑ i, ‖K.orthogonalProjectionOnto (w i)‖^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : 1 ≤ M := by omega
  rcases le_total N d with h|h
  · obtain ⟨T,_,hc⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin N))) (n := M-1) (by simp; omega)
    let K := span ℝ (↑(T.image w) : Set (Euc d))
    refine ⟨K,(finrank_span_le_card _).trans ?_,?_⟩
    · simpa using (show (T.image w).card ≤ M-1 from Finset.card_image_le.trans hc.le)
    rw [min_eq_right h,mul_div_cancel_right₀ _ hn.ne']
    calc
      _ = ∑ _i ∈ T, (1:ℝ) := by simp [hc,Nat.cast_sub h1]
      _ = ∑ i ∈ T, ‖K.orthogonalProjectionOnto (w i)‖^2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : w i ∈ K := subset_span (Finset.mem_image_of_mem w hi)
        rw [K.norm_orthogonalProjectionOnto_apply hi',hw,one_pow]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  let b := stdOrthonormalBasis ℝ (Euc d)
  let f := fun j => ∑ i, inner ℝ (b j) (w i)^2
  have hsum : ∑ j, f j = (N:ℝ) := by
    unfold f
    rw [Finset.sum_comm]
    simp [b.sum_sq_inner_right,hw]
  obtain ⟨T,_,hc,ht⟩ := subset_average f (N/(d:ℝ)) (M-1) Finset.univ
    (by simpa only [Finset.card_univ,Fintype.card_fin,finrank_euclideanSpace_fin])
    (by rw [hsum,Finset.card_univ,Fintype.card_fin,finrank_euclideanSpace_fin,
          mul_div_cancel₀ _ hd0.ne'])
  let K := span ℝ (↑(T.image b) : Set (Euc d))
  refine ⟨K,(finrank_span_le_card _).trans ?_,?_⟩
  · simpa using (show (T.image b).card ≤ M-1 from Finset.card_image_le.trans hc.le)
  rw [min_eq_left h,mul_div_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub h1]
  apply ht.trans
  unfold f
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := b.orthonormal.sum_inner_products_le (s := T) (K.starProjection (w i))
  simp only [Real.norm_eq_abs,sq_abs] at hh
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) hh
  have hmem : b j ∈ K := subset_span (Finset.mem_image_of_mem b hj)
  have hz := K.starProjection_inner_eq_zero (w i) _ hmem
  rw [inner_sub_left,real_inner_comm (b j) (w i),real_inner_comm (b j) (K.starProjection _)] at hz
  rw [sub_eq_zero.mp hz]

theorem good_orientation (hM : 2 ≤ M) (hN : M < N) (hd : M-1 ≤ d)
    (hw : ∀ i, ‖w i‖ = 1) :
    ∃ u : Fin M → Euc d, Simplex u ∧
      (M:ℝ)*N/(min d N : ℕ) ≤ ∑ i, ∑ j, inner ℝ (w i) (u j)^2 := by
  obtain ⟨K,hK,h⟩ := sample_space hM hN hd hw
  obtain ⟨u,hu,ht⟩ := prescribed_span hM hd K hK
  have hm : (0:ℝ) < M-1 := sub_pos.mpr (by exact_mod_cast (show 1 < M from hM))
  refine ⟨u,hu,le_trans ?_ (Finset.sum_le_sum (fun i _ => ht (w i)))⟩
  rw [← Finset.mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M/((M:ℝ)-1)))
  field_simp
  exact le_rfl

end ReLUSimplex
end
