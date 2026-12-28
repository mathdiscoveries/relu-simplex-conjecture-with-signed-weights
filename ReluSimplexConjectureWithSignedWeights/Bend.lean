/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Gain

/-!
# A tilted pair as a competitor

For unit target directions orthogonal to a reference antipodal pair,
tilt both sites toward the sample sum. The linear cross term pays for
the cubic increase of the student energy when the sum has squared norm
at least half the sample size.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {d N : ℕ} {w : Fin N → Euc d} {u v : Fin 2 → Euc d}

theorem pair_energy (hv : ∀ i, ‖v i‖ = 1) (β : ℝ) :
    energy v (scaled (fun _ => β)) = β^2*(1/4+kernel (inner ℝ (v 0) (v 1))/2) := by
  simp only [energy,scaled,Fin.sum_univ_two,unit_self (hv _),kernel_one,
    real_inner_comm (v 0) (v 1)]
  norm_num
  ring

theorem bend_pair {S e : Euc d} (hS : 0 < ‖S‖) (he : ‖e‖ = 1) (ho : inner ℝ S e = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v : Fin 2 → Euc d, (∀ i, ‖v i‖ = 1) ∧ inner ℝ (v 0) (v 1) = 2*t^2-1 ∧
      inner ℝ S (∑ i, v i) = 2*t*‖S‖ := by
  let x := (t/‖S‖) • S
  let y := √(1-t^2) • e
  have hxx : inner ℝ x x = t^2 := by
    rw [real_inner_self_eq_norm_sq]
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht.1 hS.le),div_mul_cancel₀ _ hS.ne']
  have hyy : inner ℝ y y = 1-t^2 := by
    rw [real_inner_self_eq_norm_sq]
    unfold y
    rw [norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,sq_sqrt (by nlinarith [ht.1,ht.2])]
  have hxy : inner ℝ x y = 0 := by simp [x,y,real_inner_smul_right,real_inner_smul_left,ho]
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm,hxy]
  refine ⟨![x+y,x-y],fun i => ?_,?_,?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq]
    fin_cases i
    · change inner ℝ (x+y) (x+y) = _
      rw [inner_add_left,inner_add_right,inner_add_right,hxx,hyy,hxy,hyx]; ring
    · change inner ℝ (x-y) (x-y) = _
      rw [inner_sub_left,inner_sub_right,inner_sub_right,hxx,hyy,hxy,hyx]; ring
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one,inner_add_left,inner_sub_right,hxx,hyy,hxy,hyx]
    ring
  · rw [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,inner_add_right,inner_add_right,
      inner_sub_right]
    unfold x
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
    ring

theorem bend_scale (hN : 1 ≤ N) {s : ℝ} (hs : (N:ℝ)/2 ≤ s^2) (hs0 : 0 ≤ s) :
    let x := (N:ℝ)^(-(1/4:ℝ))
    x ∈ Set.Icc (0:ℝ) 1 ∧ (N:ℝ)*x^2/2 ≤ s ∧ x^3 = (N:ℝ)^(-(3/4:ℝ)) := by
  intro x
  have hn : (0:ℝ) < N := by positivity
  have hx : 0 < x := by unfold x; positivity
  have he : x^4 = (N:ℝ)⁻¹ := by
    unfold x
    rw [← rpow_mul_natCast hn.le]
    rw [show -(1/4:ℝ)*(↑(4:ℕ)) = -1 by norm_num,rpow_neg hn.le,rpow_one]
  have hh : ((N:ℝ)*x^2)^2 = N := by
    rw [mul_pow,← pow_mul,show 2*2 = 4 from rfl,he]
    field_simp
  refine ⟨⟨hx.le,rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)⟩,?_,?_⟩
  · nlinarith [show 0 ≤ (N:ℝ)*x^2 by positivity]
  unfold x
  rw [← rpow_mul_natCast hn.le]
  norm_num

theorem bend_gain (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : ∀ i, ‖w i‖ = 1) (hu : Simplex u)
    (ho : ∀ i j, inner ℝ (w i) (u j) = 0) {β : ℝ} (hβ : 1/4 ≤ β) (hβ' : β ≤ 1)
    (hs : (N:ℝ)/2 ≤ ‖∑ i, w i‖^2) :
    ∃ v : Fin 2 → Euc d, (∀ i, ‖v i‖ = 1) ∧
      1/100 * (N:ℝ)^(-(3/4:ℝ)) ≤
        loss w (fun _ => 1) u (fun _ => β) - loss w (fun _ => 1) v (fun _ => β) := by
  let S := ∑ i, w i
  let x := (N:ℝ)^(-(1/4:ℝ))
  have hn : (0:ℝ) < N := by positivity
  have hS : 0 < ‖S‖ := by unfold S; nlinarith [norm_nonneg (∑ i, w i)]
  obtain ⟨hx,hx',hx3⟩ := bend_scale hN hs (norm_nonneg _)
  have ht : x/4 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨v,hv,ha,hb⟩ := bend_pair hS (hu.1 0) (by simp [S,sum_inner,ho]) ht
  have h := kernel_sum_lb hw hv
  change inner ℝ (∑ i, w i) _ = 2*(x/4)*‖∑ i, w i‖ at hb
  rw [hb] at h
  have hz : 0 ≤ ∑ i, ∑ j, inner ℝ (w i) (v j)^2 := by positivity
  have hx0 : 0 ≤ x := hx.1
  have hcross : (N:ℝ)*2*base + N*x^3/16 ≤ ∑ i, ∑ j, kernel (inner ℝ (w i) (v j)) := by
    simp only [Nat.cast_ofNat] at h
    linarith only [h,hz,mul_le_mul_of_nonneg_left hx' hx0]
  refine ⟨v,hv,?_⟩
  change x^3 = _ at hx3
  rw [uniform_loss hd hw hu.1,uniform_loss hd hw hv,hu.scaled_energy (by decide),simplexEnergy_two,
    pair_energy hv,ha,← hx3]
  simp only [ho,kernel_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  have hβ0 : 0 ≤ β := by linarith
  have hc := mul_le_mul_of_nonneg_left hcross (div_nonneg hβ0 hn.le)
  rw [mul_add,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hn.ne',
    show β/(N:ℝ)*(N*x^3/16) = β*x^3/16 by field_simp] at hc
  have hk := mul_le_mul_of_nonneg_left (kernel_cubic ht).2 (sq_nonneg β)
  have hx3' : 0 ≤ x^3 := by positivity
  rw [show 2*(β/2/N)*(N*(2*base)) = β*2*base by field_simp]
  simp only [div_eq_mul_inv] at hc hk ⊢
  linarith only [hc,hk,mul_le_mul_of_nonneg_right (show β^2 ≤ β by nlinarith) hx3',
    mul_le_mul_of_nonneg_right hβ hx3',hx3']

end ReLUSimplex
end
