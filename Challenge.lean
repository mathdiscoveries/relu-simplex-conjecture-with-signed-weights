/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Sharp simplex bounds for signed ReLU compression

Admissible signed measures live in the ambient space with both Jordan parts concentrated
on the sphere. Finite lists use ordered indices, allowing repeated directions.
The finite-target experiment samples independent arrays from two marginal laws.
-/

@[expose] public section

noncomputable section
namespace ReLUSimplex

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

/-- The Gaussian ReLU kernel at correlation `t` in the interval `[-1,1]`. -/
def kernel (t : ℝ) : ℝ :=
  (Real.sqrt (1 - t ^ 2) + t * (Real.pi - Real.arccos t)) / (2 * Real.pi)

/-- Energy of the uniform simplex with `p ≥ 2` vertices, or a single point for `p = 1`. -/
def simplexEnergy (p : ℕ) : ℝ :=
  if p = 1 then 1 / 2 else
    (kernel 1 + ((p : ℝ) - 1) * kernel (-1 / ((p : ℝ) - 1))) / (p : ℝ)

/-- The full quadratic form of the kernel matrix, including diagonal terms. -/
def energy {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * kernel (inner ℝ (v i) (v j))

/-- Unit directions with the regular simplex Gram matrix. A single unit vector qualifies. -/
def Simplex {p d : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧
    ∀ i j, i ≠ j → inner ℝ (u i) (u j) = -1 / ((p : ℝ) - 1)

/-- The signed sum of point masses. Coincident sites contribute their net weight. -/
def atoms {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n → ℝ) :
    SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i, x i • (Measure.dirac (v i)).toSignedMeasure

/-- Mass one on the unit sphere with at most `p` points carrying the positive part. -/
def Admissible {d : ℕ} (p : ℕ) (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ν Set.univ = 1 ∧ (∀ᵐ v ∂ν.totalVariation, ‖v‖ = 1) ∧
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card ≤ p ∧
      ∀ᵐ v ∂ν.toJordanDecomposition.posPart, v ∈ S

/-- Integration of a real function against the positive part minus the negative part. -/
def signedIntegral {d : ℕ} (ν : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ v, f v ∂ν.toJordanDecomposition.posPart) - ∫ v, f v ∂ν.toJordanDecomposition.negPart

/-- The list of equality measures. Reflection has coefficient zero for one or two sites. -/
def Extremal {d : ℕ} (p : ℕ) (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ u : Fin p → EuclideanSpace ℝ (Fin d), Simplex u ∧ ∃ τ : ℝ, 0 ≤ τ ∧ (p ≤ 2 → τ = 0) ∧
    ν = (1 + τ) • atoms u (fun _ => (p : ℝ)⁻¹) -
      τ • atoms (fun i => -u i) (fun _ => (p : ℝ)⁻¹)

/-- The four Moore–Penrose equations for a real square matrix and its pseudoinverse. -/
def Penrose {M : ℕ} (G H : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  G * H * G = G ∧ H * G * H = H ∧ (G * H).transpose = G * H ∧ (H * G).transpose = H * G

/-- The symmetric coefficient box with no constraint at infinite radius. -/
def InBox {M : ℕ} (B : ℝ≥0∞) (b : Fin M → ℝ) : Prop :=
  B = ∞ ∨ ∀ i, |b i| ≤ B.toReal

/-- Clip the unconstrained mean to radius `p B / M`, leaving it unchanged at infinity. -/
def clippedMean (M p : ℕ) (μ : ℝ) (B : ℝ≥0∞) : ℝ :=
  let y := (1 / (2 * Real.pi)) * μ / simplexEnergy p
  let r := (p : ℝ) * B.toReal / M
  if B = ∞ then y else max (-r) (min r y)

/-- Limit loss for target second moment `C` and mean output coefficient `μ`. -/
def limitLoss {M d : ℕ} (C μ : ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ) : ℝ :=
  C - 2 * (1 / (2 * Real.pi)) * μ * ((∑ i, b i) / M) + energy v b / (M : ℝ) ^ 2

/-- Mean squared difference of the two width-normalized networks on standard Gaussian input. -/
def loss {N M d : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ) : ℝ :=
  ∫ X, (((∑ i, a i * max (inner ℝ (w i) X) 0) / (N : ℝ)) -
    ((∑ i, b i * max (inner ℝ (v i) X) 0) / (M : ℝ))) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))

/-- The direction law in the sampling assumption. The projection bound is imposed
for each unit vector, equivalently bounding the supremum of their subgaussian norms. -/
def DirectionLaw {d : ℕ} (W : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ) : Prop :=
  W Set.univ = 1 ∧ (∀ᵐ w ∂W, ‖w‖ = 1) ∧ (∫ w, w ∂W) = 0 ∧
    ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      sInf {q : ℝ | 0 < q ∧ (∫ w, Real.exp ((inner ℝ u w) ^ 2 / q ^ 2) ∂W) ≤ 2}
        ≤ σ / Real.sqrt d

/-- Infimum of realized loss over the box and all unit lists, restricting to
simplices when `onlySimplex` is true (used for the antipodal comparison). -/
def bestLoss {N d : ℕ} (M : ℕ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ)
    (B : ℝ≥0∞) (onlySimplex : Bool) : ℝ :=
  sInf {r : ℝ | ∃ (v : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ),
    (∀ i, ‖v i‖ = 1) ∧ (onlySimplex = true → Simplex v) ∧ InBox B b ∧ loss w a v b = r}

/-- The positive-entry bound for finite real lists, including the precise equality test
when the number of slots is the budget. The one-slot off-diagonal test is vacuous. -/
theorem positive_weights (p n d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1)
    (hx : (∑ i, x i) = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    simplexEnergy p ≤ energy v x ∧
      (n = p → (energy v x = simplexEnergy p ↔ (∀ i, x i = (p : ℝ)⁻¹) ∧
        (∀ i j, i ≠ j → inner ℝ (v i) (v j) = -1 / ((p : ℝ) - 1)))) := by
  sorry

/-- Kernel identity for two unit ReLU features, including parallel and antipodal inputs. -/
theorem gaussian_kernel (d : ℕ) (hd : 1 ≤ d) (u v : EuclideanSpace ℝ (Fin d))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ X, max (inner ℝ u X) 0 * max (inner ℝ v X) 0 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      kernel (inner ℝ u v) := by
  sorry

/-- The second moment of any finite weighted sum of unit ReLU features is its
kernel energy. This also identifies the energy without a mass or sign condition. -/
theorem gaussian_energy (n d : ℕ) (hd : 1 ≤ d) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1) :
    (∫ X, (∑ i, x i * max (inner ℝ (v i) X) 0) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = energy v x := by
  sorry

/-- Theorem 1 for signed Borel measures. The negative part may be diffuse.
The kernel double integral and Gaussian square agree, with equality in the lower
bound precisely for the stated simplex and reflection measures. -/
theorem signed_bound (p d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))) (hν : Admissible p ν) :
    let Q := signedIntegral ν (fun u => signedIntegral ν (fun v => kernel (inner ℝ u v)))
    Q = (∫ X, (signedIntegral ν (fun v => max (inner ℝ v X) 0)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    simplexEnergy p ≤ Q ∧ (Q = simplexEnergy p ↔ Extremal p ν) := by
  sorry

/-- For arbitrary list length, equality after combining weights at coincident directions. -/
theorem list_equality (p n d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1)
    (hx : (∑ i, x i) = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    energy v x = simplexEnergy p ↔ Extremal p (atoms v x) := by
  sorry

/-- The dimension threshold for simplex existence and attainment among admissible
signed measures, including the one-point case. -/
theorem attainment (p d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d) :
    ((∃ u : Fin p → EuclideanSpace ℝ (Fin d), Simplex u) ↔ p - 1 ≤ d) ∧
    ((∃ ν : SignedMeasure (EuclideanSpace ℝ (Fin d)), Admissible p ν ∧
      signedIntegral ν (fun u => signedIntegral ν (fun v => kernel (inner ℝ u v))) =
        simplexEnergy p) ↔ p - 1 ≤ d) := by
  sorry

/-- Increasing the positive budget strictly lowers the simplex energy. -/
theorem strict_decrease (p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) :
    simplexEnergy q < simplexEnergy p := by
  sorry

/-- Corollary 2, objective (30). For arbitrary unit lists the pseudoinverse exists,
its entry sum is the reciprocal minimum energy, and only simplices reach the bound.
On a simplex the uniform minimizer is unique. -/
theorem frame_objective (M d : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) :
    let G : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j => kernel (inner ℝ (v i) (v j))
    (∃! H, Penrose G H) ∧
    ∀ H, Penrose G H →
      let R := ∑ i, ∑ j, H i j
      0 < R ∧ (∃ x : Fin M → ℝ, (∑ i, x i) = 1 ∧ energy v x = R⁻¹) ∧
      (∀ x : Fin M → ℝ, (∑ i, x i) = 1 → R⁻¹ ≤ energy v x) ∧
      R ≤ (simplexEnergy M)⁻¹ ∧ (R = (simplexEnergy M)⁻¹ ↔ Simplex v) ∧
      (d < M - 1 → R < (simplexEnergy M)⁻¹) ∧
      (Simplex v → ∀ x : Fin M → ℝ, (∑ i, x i) = 1 →
        (energy v x = R⁻¹ ↔ ∀ i, x i = (M : ℝ)⁻¹)) := by
  sorry

/-- Corollary 2 for the limit loss. The clipped minimum is attained. The equality
test covers zero, finite positive and infinite boxes and specializes to uniform
coefficients on a simplex at full budget and positive radius. -/
theorem clipped_optimum (M p d : ℕ) (hM : 2 ≤ M) (hp : 1 ≤ p) (hpm : p ≤ M)
    (hd : 1 ≤ d) (hpd : p - 1 ≤ d) (C μ : ℝ) (hμ : μ ≠ 0) (B : ℝ≥0∞) :
    let feasible := fun (v : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ) =>
      (∀ i, ‖v i‖ = 1) ∧ InBox B b ∧ (Finset.univ.filter (fun i => 0 < μ * b i)).card ≤ p
    let z₀ := clippedMean M p μ B
    let opt := C - 2 * (1 / (2 * Real.pi)) * μ * z₀ + simplexEnergy p * z₀ ^ 2
    (∃ v b, feasible v b ∧ limitLoss C μ v b = opt) ∧
    ∀ v b, feasible v b →
      let z := (∑ i, b i) / (M : ℝ)
      opt ≤ limitLoss C μ v b ∧
      (limitLoss C μ v b = opt ↔ B = 0 ∨
        (z = z₀ ∧ z ≠ 0 ∧ Extremal p (atoms v (fun i => b i / (M * z))))) ∧
      (p = M → 0 < B → (limitLoss C μ v b = opt ↔ Simplex v ∧ ∀ i, b i = z₀)) := by
  sorry

/-- Theorem 3. One universal constant and one measurable event per experiment and
confidence parameter work for all orientations, coefficient boxes and competitors.
The orientation estimate includes attained box minima. The unrestricted comparison
uses the extra three-halves power for arbitrary pairs. -/
theorem finite_targets :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M N d : ℕ), 2 ≤ M → M < N → M - 1 ≤ d →
    ∀ (A σ μ t : ℝ), 0 < A → 0 < σ → μ ≠ 0 → 0 < t →
    ∀ (W : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure ℝ), DirectionLaw W σ →
      P Set.univ = 1 → (∀ᵐ a ∂P, |a| ≤ A) → (∫ a, a ∂P) = μ →
    let law := (Measure.pi (fun _ : Fin N => W)).prod (Measure.pi (fun _ : Fin N => P))
    ∃ event, MeasurableSet event ∧
      1 - 3 * Real.exp (-(t ^ 2) / 2) - Real.exp (-(d : ℝ)) ≤ law.real event ∧
      ∀ (w : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ), (w, a) ∈ event →
      ∀ u : Fin M → EuclideanSpace ℝ (Fin d), Simplex u →
      (∀ u' : Fin M → EuclideanSpace ℝ (Fin d), Simplex u' → ∀ B : ℝ, 0 ≤ B →
        let err := C * A * B * (σ ^ 2 / d + t * (1 + σ) / Real.sqrt N)
        let box := {b : Fin M → ℝ | ∀ i, |b i| ≤ B}
        (∀ b ∈ box, |loss w a u b - loss w a u' b| ≤ err) ∧
        (∃ r r' : ℝ, IsLeast (loss w a u '' box) r ∧ IsLeast (loss w a u' '' box) r' ∧
          |r - r'| ≤ err)) ∧
      (∀ B : ℝ≥0∞,
        let ref := loss w a u (fun _ => clippedMean M M μ B)
        let rate := σ ^ 2 * (1 / (d : ℝ) + 1 / (N : ℝ)) + t ^ 2 / N
        let gap := ref - bestLoss M w a B (decide (M = 2))
        0 ≤ gap ∧ gap ≤ C * A ^ 2 * rate ∧
        (M = 2 → 0 ≤ ref - bestLoss M w a B false ∧
          ref - bestLoss M w a B false ≤
            C * A ^ 2 * (rate + (t / Real.sqrt N) ^ (3 / 2 : ℝ)))) := by
  sorry

/-- Sharpness in Theorem 3 with the explicit constant from the proof. Coefficients of
the target are identically one. A fixed reference and a finitely supported direction
law work for every box of radius at least one. Every sample from the support admits
the orientation gain. For two sites an event of probability at least `1 - 16/d`
also gives the slower rate against arbitrary pairs. -/
theorem sharp_rates (M N d : ℕ) (hM : 2 ≤ M) (hN : M < N)
    (heven : Even d) (hd : 2 * M ≤ d) :
    ∃ (W : Measure (EuclideanSpace ℝ (Fin d))) (S : Finset (EuclideanSpace ℝ (Fin d)))
      (u : Fin M → EuclideanSpace ℝ (Fin d)),
      DirectionLaw W 4 ∧ W (↑S : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧ Simplex u ∧
      (∀ w : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, w i ∈ S) → ∀ B : ℝ≥0∞, 1 ≤ B →
        let b := fun _ : Fin M => clippedMean M M 1 B
        let a := fun _ : Fin N => (1 : ℝ)
        let r := (1 / 200 : ℝ) * (1 / (d : ℝ) + 1 / (N : ℝ))
        InBox B b ∧ (∃ v : Fin M → EuclideanSpace ℝ (Fin d), Simplex v ∧
          r ≤ loss w a u b - loss w a v b) ∧
          r ≤ loss w a u b - bestLoss M w a B (decide (M = 2))) ∧
      (M = 2 → ∃ event, MeasurableSet event ∧
        1 - 16 / (d : ℝ) ≤ (Measure.pi (fun _ : Fin N => W)).real event ∧
        ∀ w ∈ event, ∀ B : ℝ≥0∞, 1 ≤ B →
          let a := fun _ : Fin N => (1 : ℝ)
          (1 / 200 : ℝ) * (1 / (d : ℝ) + (N : ℝ) ^ (-(3 / 4 : ℝ))) ≤
            loss w a u (fun _ => clippedMean M M 1 B) - bestLoss M w a B false) := by
  sorry

end ReLUSimplex
end
