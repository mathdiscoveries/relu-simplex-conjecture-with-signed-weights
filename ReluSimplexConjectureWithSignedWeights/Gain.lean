/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Orientation

/-!
# Lower bound from a change of simplex orientation

When the reference is orthogonal to the sample, only the constant kernel
term contributes to its cross term. The quadratic lower bound on the even
remainder gives an improvement at the favorable orientation.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Matrix
open scoped ENNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {M N d : ℕ} {w : Fin N → Euc d} {u v : Fin M → Euc d}

theorem simplex_range (hM : 2 ≤ M) :
    base ≤ simplexEnergy M ∧ simplexEnergy M ≤ 1/2 ∧
      simplexEnergy M - base ≤ 1/(M:ℝ) := by
  have hm : (0:ℝ) < M-1 := sub_pos.mpr (by exact_mod_cast (show 1 < M from hM))
  have hm' : (1:ℝ) ≤ M-1 := by
    have : (2:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hm0 : (0:ℝ) < M := by positivity
  have h := angle_bounds hM
  let s := -1/((M:ℝ)-1)
  have hs : s ∈ Set.Icc (-1:ℝ) 1 := ⟨h.1,h.2.le⟩
  obtain ⟨hl,hu⟩ := remK_range hs
  have hl' := mul_le_mul_of_nonneg_left ((by positivity : 0 ≤ s^2/16).trans hl) hm.le
  have hu' := mul_le_mul_of_nonneg_left hu hm.le
  have ha : ((M:ℝ)-1)*s = -1 := mul_div_cancel₀ _ hm.ne'
  have hb : ((M:ℝ)-1)*s^2 ≤ 1 := by
    rw [sq,← mul_assoc,ha]
    linarith [hs.1]
  unfold remK at hl' hu'
  rw [simplexEnergy,ite_eq_right (by omega),kernel_one]
  change base ≤ (1/2+((M:ℝ)-1)*kernel s)/M ∧ _
  refine ⟨(le_div_iff₀ hm0).mpr (by linarith only [base_range.2,hl',ha]),
    (div_le_iff₀ hm0).mpr (by linarith [mul_le_mul_of_nonneg_left (kernel_range hs).2 hm.le]),?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ hm0,add_mul,div_mul_cancel₀ _ hm0.ne']
  change 1/2+((M:ℝ)-1)*kernel s ≤ _
  linarith only [base_range.1,hu',hb,ha]

theorem sharp_beta (hM : 2 ≤ M) {B : ℝ≥0∞} (hB : 1 ≤ B) :
    let β := clippedMean M M 1 B
    1/4 ≤ β ∧ β ≤ 1 ∧ InBox B (fun _ : Fin M => β) := by
  let y := base/simplexEnergy M
  obtain ⟨h₁,h₂,_⟩ := simplex_range hM
  have he := simplexEnergy_pos (by omega : 1 ≤ M)
  have hl : 1/4 ≤ y := (le_div_iff₀ he).mpr (by linarith [base_range.1])
  have hu : y ≤ 1 := (div_le_iff₀ he).mpr (by linarith)
  by_cases ht : B = ∞
  · simp only [clippedMean,ht,ite_true,mul_one]
    exact ⟨hl,hu,Or.inl rfl⟩
  have hb : 1 ≤ B.toReal := by simpa using ENNReal.toReal_mono ht hB
  have heq : clippedMean M M 1 B = y := by
    simp only [clippedMean,ite_eq_right ht,mul_one,mul_div_cancel_left₀ _ (by positivity : (M:ℝ) ≠ 0)]
    change max _ (min _ y) = y
    rw [min_eq_right (hu.trans hb),max_eq_right (by linarith)]
  rw [heq]
  exact ⟨hl,hu,Or.inr fun _ => by rw [abs_of_nonneg (by linarith : 0 ≤ y)]; linarith⟩

theorem uniform_loss (hd : 1 ≤ d) (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (β : ℝ) :
    loss w (fun _ => 1) v (fun _ => β) =
      energy w (scaled (fun _ => 1)) -
        2*(β/M/N)*(∑ i, ∑ j, kernel (inner ℝ (w i) (v j))) +
          energy v (scaled (fun _ => β)) := by
  rw [loss_expand hd hw hv,Finset.sum_comm]
  simp only [dotProduct,Function.comp_apply,score,scaled,← Finset.mul_sum]
  ring

theorem kernel_sum_lb (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    (N:ℝ)*M*base + inner ℝ (∑ i, w i) (∑ j, v j)/4 +
      (∑ i, ∑ j, inner ℝ (w i) (v j)^2)/16 ≤
      ∑ i, ∑ j, kernel (inner ℝ (w i) (v j)) := by
  have h (i j) : base + inner ℝ (w i) (v j)/4 + inner ℝ (w i) (v j)^2/16 ≤
      kernel (inner ℝ (w i) (v j)) := by
    have := (remK_range (unit_inner (hw i) (hv j))).1
    unfold remK at this
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_div,← inner_sum,← sum_inner,← mul_assoc] at hh
  exact hh

theorem rotated_gain (hM : 2 ≤ M) (hN : M < N) (hd : M-1 ≤ d)
    (hw : ∀ i, ‖w i‖ = 1) (hu : Simplex u)
    (ho : ∀ i j, inner ℝ (w i) (u j) = 0) {β : ℝ} (hβ : 1/4 ≤ β) :
    ∃ v : Fin M → Euc d, Simplex v ∧
      1/200 * (1/(d:ℝ)+1/(N:ℝ)) ≤
        loss w (fun _ => 1) u (fun _ => β) - loss w (fun _ => 1) v (fun _ => β) ∧
      1/100 * (1/(d:ℝ)) ≤
        loss w (fun _ => 1) u (fun _ => β) - loss w (fun _ => 1) v (fun _ => β) := by
  obtain ⟨v,hv,hs⟩ := good_orientation hM hN hd hw
  have hd' : 1 ≤ d := by omega
  have hn : 1 ≤ N := by omega
  have hm : 1 ≤ M := by omega
  have hmin : (0:ℝ) < (min d N : ℕ) := by exact_mod_cast (by omega : 0 < min d N)
  have h1 := one_div_le_one_div_of_le hmin (by exact_mod_cast min_le_left d N : ((min d N : ℕ):ℝ) ≤ d)
  have h2 := one_div_le_one_div_of_le hmin (by exact_mod_cast min_le_right d N : ((min d N : ℕ):ℝ) ≤ N)
  refine ⟨v,hv,?_⟩
  have hb : 0 < β := by linarith
  have h := kernel_sum_lb hw hv.1
  rw [hv.centered hM,inner_zero_right] at h
  have hl : β/8/(min d N : ℕ) ≤ loss w (fun _ => 1) u (fun _ => β) -
      loss w (fun _ => 1) v (fun _ => β) := by
    rw [uniform_loss hd' hw hu.1,uniform_loss hd' hw hv.1,hu.scaled_energy hm,hv.scaled_energy hm]
    simp only [ho,kernel_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he : β/8/(min d N : ℕ) = 2*(β/M/N)*(M*N/(min d N : ℕ)/16) := by field_simp; ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ β/M/N),
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ β/M/N)]
  have hh := div_le_div_of_nonneg_right hβ hmin.le
  have hp := one_div_pos.mpr hmin
  simp only [div_eq_mul_inv] at hl hh h1 h2 hp ⊢
  constructor <;> linarith only [hl,hh,h1,h2,hp]

end ReLUSimplex
end
