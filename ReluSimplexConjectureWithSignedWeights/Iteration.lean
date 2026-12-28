/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Support

/-!
# A finite-dimensional certificate at each iteration

The two blocks represent the quadratic kernel and the square of the previous
kernel. In the second block the test vector combines the projector on the
positive features with the outer product of the previous test vector.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real
local notation "V" ι:arg => EuclideanSpace ℝ ι
variable {n d p : ℕ} {v : Fin n → V (Fin d)} {x : Fin n → ℝ}

set_option maxHeartbeats 1000000 in
theorem iter_support (hp : 3 ≤ p) (hv : ∀ i, ‖v i‖ = 1)
    (hc : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {P : V (Fin d × Fin d)} {w : V (Fin d)} (hP : ‖P‖^2 ≤ (p:ℝ)-1) (hw : ‖w‖ ≤ 1)
    (hdata : ∀ i, let δ := ‖w‖^2 - inner ℝ w (v i)
                  let y := inner ℝ P (outer (v i))
                  0 ≤ y ∧ y ≤ 1-‖w‖^2+2*δ-δ^2 ∧ (0 < x i → δ = 0 ∧ y = 1-‖w‖^2))
    (j : ℕ) :
    let m := (p:ℝ)-1
    let s := -1/m
    let A := r^2/2/m
    let E := (rootApprox (r^2) j + m * rootApprox ((r*s)^2) j)/p
    ∃ (ι : Type) (_ : Fintype ι) (F : Fin n → V ι) (Z : V ι) (q k : ℝ),
      (∀ i l, inner ℝ (F i) (F l) = rootApprox ((r*inner ℝ (v i) (v l))^2) j) ∧
      ‖Z‖^2 ≤ E ∧ Contact A (‖w‖^2) E q k ∧
      ∀ i, 0 ≤ inner ℝ Z (F i) ∧ inner ℝ Z (F i) ≤ q + 2*k*(‖w‖^2-inner ℝ w (v i)) ∧
        (0 < x i → inner ℝ Z (F i) = q) := by
  let m := (p:ℝ)-1
  let s := -1/m
  let A := r^2/2/m
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hm : 2 ≤ m := by unfold m; linarith
  have hm0 : 0 < m := by linarith
  have hs : s^2 ≤ 1/4 := by
    have h1 : -1/2 ≤ s := (le_div_iff₀ hm0).mpr (by linarith)
    have h2 : s < 0 := div_neg_of_neg_of_pos (by norm_num) hm0
    nlinarith
  have ha : 0 ≤ A := by unfold A; positivity
  have ha' : A ≤ 1/4 := (div_le_iff₀ hm0).mpr (by nlinarith)
  have hw' : ‖w‖^2 ≤ 1 := by nlinarith [norm_nonneg w]
  let a := √(r^2/2)
  let G := fun i => a • outer (v i)
  let U := (a/m) • P
  have haa : a^2 = r^2/2 := Real.sq_sqrt (by positivity)
  have hg (i l) : inner ℝ (G i) (G l) = (r*inner ℝ (v i) (v l))^2/2 := by
    simp only [G,real_inner_smul_left,real_inner_smul_right,outer_inner,← mul_assoc,← sq,haa]
    ring
  have hu : ‖U‖^2 ≤ A := by
    rw [show U = (a/m) • P from rfl, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,haa]
    refine (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ r^2/2/m^2)).trans ?_
    change r^2/2/m^2*m ≤ r^2/2/m
    field_simp
    exact le_rfl
  have hei (i) : inner ℝ U (G i) = A * inner ℝ P (outer (v i)) := by
    simp only [U,G,real_inner_smul_left,real_inner_smul_right,A,← haa]
    ring
  have hbase : (r^2/2 + m*((r*s)^2/2))/p = A := by
    unfold s A
    field_simp
    unfold m
    ring
  induction j with
  | zero =>
    dsimp only [rootApprox]
    rw [hbase]
    refine ⟨_,inferInstance,G,U,A*(1-‖w‖^2),A,hg,hu,?_,fun i => ?_⟩
    · refine ⟨mul_nonneg ha (sub_nonneg.mpr hw'),?_,?_,le_rfl,by linarith⟩ <;>
        nlinarith [mul_nonneg ha (sq_nonneg ‖w‖)]
    · rw [hei]
      obtain ⟨hy,hy',he⟩ := hdata i
      exact ⟨mul_nonneg ha hy,by
        linarith only [mul_le_mul_of_nonneg_left hy' ha,
          mul_nonneg ha (sq_nonneg (‖w‖^2-inner ℝ w (v i)))],fun hi => by rw [(he hi).2]⟩
  | succ j ih =>
    obtain ⟨ι,inst,F,Z,q,k,hF,hZ,hq,hf⟩ := ih
    let D := rootApprox (r^2) j
    let L := rootApprox ((r*s)^2) j
    let E := (D+m*L)/p
    let b := (D-L)/p
    let c := L/E
    obtain ⟨hd,hl,hld,hl'⟩ := iter_bounds hr hr' hs j
    have he : 0 < E := by unfold E D L; positivity
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hld) hp0.le
    have hc0 : 0 ≤ c := div_nonneg hl he.le
    have hce : c*E = L := div_mul_cancel₀ L he.ne'
    have hei' : E = b+c*E := by rw [hce]; unfold E b m; field_simp; ring
    have hc1 : c ≤ 1 := (div_le_iff₀ he).mpr (by rw [one_mul]; linarith)
    have hdi : D = p*b+c*E := by rw [hce]; unfold b; field_simp; ring
    have hnew : ((r^2+D^2)/2 + m*(((r*s)^2+L^2)/2))/p = A+(b*D+c*E^2)/2 := by
      rw [show c*E^2 = L*E by rw [sq,← mul_assoc,hce],← hbase]
      unfold b E
      ring
    obtain ⟨J,hJ,hj,hjp⟩ := test_projector F hc
    let B := b • J + c • outer Z
    have hB : ‖B‖^2 ≤ b*D+c*E^2 :=
      next_norm hJ (hj Z).2 hZ hb hc0 hdi hei'
    let u := √(1/2 : ℝ)
    have hu2 : u*u = 1/2 := Real.mul_self_sqrt (by norm_num)
    have hblock (z z' : V (Fin d × Fin d)) (y y' : V (ι × ι)) :
        inner ℝ (joinVec z (u • y)) (joinVec z' (u • y')) =
          inner ℝ z z' + inner ℝ y y'/2 := by
      rw [join_inner,real_inner_smul_left,real_inner_smul_right,← mul_assoc,hu2]
      ring
    dsimp only [rootApprox]
    rw [hnew]
    refine ⟨_,inferInstance,fun i => joinVec (G i) (u • outer (F i)),joinVec U (u • B),
      _,_,fun i l => ?_,?_,hq.step ha hw' hb hd.le hc0 (hce.trans_le hl'),fun i => ?_⟩
    · rw [hblock,hg,outer_inner,hF]; ring
    · rw [← real_inner_self_eq_norm_sq,hblock,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      linarith only [hu,hB]
    · rw [hblock,hei]
      unfold B
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,outer_inner]
      have hd' : ‖F i‖^2 = D := by rw [← real_inner_self_eq_norm_sq,hF,unit_self (hv i),mul_one]
      obtain ⟨hy,hy',hy''⟩ := hdata i
      obtain ⟨hz,hz'⟩ := hj (F i)
      obtain ⟨h₁,h₂,h₃⟩ := hf i
      exact ⟨by positivity,hq.major ha ha' hb hc0 hc1 hy' (hz'.trans_eq hd') h₁ h₂,
        fun hi => by rw [(hy'' hi).2,hjp i hi,hd',h₃ hi]⟩

end ReLUSimplex
end
