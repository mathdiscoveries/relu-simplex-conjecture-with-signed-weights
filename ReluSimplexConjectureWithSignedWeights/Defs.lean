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
# ReLU energy, signed measures and compression losses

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

end ReLUSimplex
end
