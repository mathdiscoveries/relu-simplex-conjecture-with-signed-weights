/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Affine
public import ReluSimplexConjectureWithSignedWeights.Root

/-!
# Supporting functions for the iterated square-root approximation

For budget p ≥ 3 the diagonal D and the simplex off-diagonal L determine
the norm budget E for a supporting vector. The slope k and contact value q
carry the perpendicular displacement through the iteration.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Module Submodule
local notation "V" ι:arg => EuclideanSpace ℝ ι
variable {ι κ : Type} [Fintype ι] [Fintype κ] {p n d : ℕ}

/-- The coefficient bounds for an affine majorant with displacement parameter R. -/
structure Contact (A R E q k : ℝ) : Prop where
  q0 : 0 ≤ q
  qe : q ≤ E
  err : E-q ≤ 6/5*A*R
  low : A ≤ k
  high : k ≤ 6/5*A

variable {A R E q k b c D : ℝ}
theorem Contact.step (h : Contact A R E q k) (ha : 0 ≤ A) (hr : R ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ D) (hc : 0 ≤ c) (hl : c*E ≤ 1/6) :
    Contact A R (A+(b*D+c*E^2)/2) (A*(1-R)+(b*D+c*q^2)/2) (A+c*q*k) := by
  have hq := h.q0
  have hk := ha.trans h.low
  have hce := (mul_le_mul_of_nonneg_left h.qe hc).trans hl
  have he := hq.trans h.qe
  have hr0 : 0 ≤ A*R := by linarith [h.err,h.qe]
  refine ⟨by have := sub_nonneg.mpr hr; positivity, ?_, ?_, by
    linarith [show 0 ≤ c*q*k by positivity], ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h.qe 2) hc]
  · have hh := mul_le_mul (show c*(E+q) ≤ 1/3 by linarith) h.err
      (sub_nonneg.mpr h.qe) (by norm_num)
    linarith only [hh]
  · linarith [mul_le_mul hce h.high hk (by norm_num)]

theorem Contact.major (h : Contact A R E q k) (ha : 0 ≤ A) (ha' : A ≤ 1/4)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {y z f δ : ℝ} (hy : y ≤ 1-R+2*δ-δ^2) (hz : z ≤ D)
    (hf : 0 ≤ f) (hu : f ≤ q+2*k*δ) :
    A*y+(b*z+c*f^2)/2 ≤ A*(1-R)+(b*D+c*q^2)/2+2*(A+c*q*k)*δ := by
  have hsq : 2*c*k^2 ≤ A := by
    have hk := pow_le_pow_left₀ (ha.trans h.low) h.high 2
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg k)]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hu 2) hc
  linarith only [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb, ht,
    mul_le_mul_of_nonneg_right hsq (sq_nonneg δ)]

/-- Concatenation with the Euclidean sum norm. -/
def joinVec (u : V ι) (v : V κ) : V (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)

theorem join_inner (u u' : V ι) (v v' : V κ) :
    inner ℝ (joinVec u v) (joinVec u' v') = inner ℝ u u' + inner ℝ v v' := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, joinVec]

theorem test_projector (F : Fin n → V ι) {x : Fin n → ℝ}
    (hc : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    ∃ J : V (ι × ι), ‖J‖^2 ≤ (p:ℝ) ∧
      (∀ z, 0 ≤ inner ℝ J (outer z) ∧ inner ℝ J (outer z) ≤ ‖z‖^2) ∧
      ∀ i, 0 < x i → inner ℝ J (outer (F i)) = ‖F i‖^2 := by
  classical
  let S := (Finset.univ.filter (fun i => 0 < x i)).image F
  let K := span ℝ (↑S : Set (V ι))
  have hk : finrank ℝ K ≤ p := by
    refine (finrank_span_le_card (↑S : Set (V ι))).trans ?_
    simpa using (show S.card ≤ p from Finset.card_image_le.trans hc)
  obtain ⟨J,hJ,he⟩ := projection_test K
  refine ⟨J,hJ.trans_le (by exact_mod_cast hk),fun z => ?_,fun i hi => ?_⟩
  · rw [he]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (K.norm_orthogonalProjectionOnto_apply_le _) 2⟩
  · have hmem : F i ∈ K := subset_span (Finset.mem_image.mpr ⟨i, by simp [hi],rfl⟩)
    rw [he,K.norm_orthogonalProjectionOnto_apply hmem]

theorem next_norm {J : V (ι × ι)} {Z : V ι} (hJ : ‖J‖^2 ≤ (p:ℝ))
    (hi : inner ℝ J (outer Z) ≤ ‖Z‖^2) (hZ : ‖Z‖^2 ≤ E)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hD : D = p*b+c*E) (he : E = b+c*E) :
    ‖b • J + c • outer Z‖^2 ≤ b*D+c*E^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right]
  simp only [real_inner_smul_left,real_inner_smul_right,outer_inner]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm J (outer Z)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hZ 2) (sq_nonneg c)
  linarith only [hh,mul_le_mul_of_nonneg_left hJ (sq_nonneg b),
    mul_le_mul_of_nonneg_left (hi.trans hZ) (mul_nonneg hb hc),
    congrArg (fun x => b*x) hD, congrArg (fun x => c*E*x) he]

theorem iter_bounds {r s : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hs : s^2 ≤ 1/4) (j : ℕ) :
    0 < rootApprox (r^2) j ∧ 0 ≤ rootApprox ((r*s)^2) j ∧
    rootApprox ((r*s)^2) j ≤ rootApprox (r^2) j ∧ rootApprox ((r*s)^2) j ≤ 1/6 := by
  have ha : (r*s)^2 ≤ r^2/4 := by rw [mul_pow]; nlinarith
  have hb : r^2 ≤ 1 := by nlinarith
  induction j with
  | zero => simp only [rootApprox]; exact ⟨by positivity,by positivity,by nlinarith,by linarith⟩
  | succ j ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    simp only [rootApprox]
    exact ⟨by positivity,by positivity,by nlinarith,by nlinarith⟩

end ReLUSimplex
end
