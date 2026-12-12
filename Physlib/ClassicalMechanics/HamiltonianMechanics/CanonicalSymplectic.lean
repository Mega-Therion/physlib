/-
Copyright (c) 2026 R. W. Yett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R. W. Yett
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
/-!

# Canonical symplectic form and Poisson structure

The coordinate symplectic form on momentum-first phase space and its relation to the Poisson
bracket.

## i. Overview

On a complete real inner-product space `X`, phase space is the product `X × X` with the
momentum-first convention of `hamiltonEqOp` and `poissonBracket`. The canonical symplectic form
is the pairing

$$\omega\bigl((δp, δq), (δp', δq')\bigr) = \langle δp, δq'\rangle - \langle δp', δq\rangle.$$

The Hamiltonian vector field of an observable `H` is the phase-space vector
`X_H = (-∇_q H, ∇_p H)`, whose integral curves are Hamilton's equations. Pairing two such
fields with `ω` recovers the Poisson bracket up to sign:

$$\{f, g\} = -\omega(X_f, X_g).$$

A (pointwise) canonical transformation is a phase-space map that pulls Poisson brackets back to
Poisson brackets. Translations of phase space are canonical; the identity is canonical.

This file stays in the coordinate `X × X` formulation used by `PoissonBracket.lean`. The
PhyslibAlpha symplectic vector-space / moment-map API is a parallel abstraction and is not
imported here.

## ii. Key results

- `canonicalSymplectic` : the canonical symplectic pairing on `X × X`
- `canonicalSymplectic_self` : the form is alternating
- `canonicalSymplectic_skew` : the form is skew-symmetric
- `hamiltonianVectorField` : Hamiltonian vector field in momentum-first coordinates
- `poissonBracket_eq_neg_canonicalSymplectic` : `{f,g} = -ω(X_f, X_g)`
- `PreservesPoissonBracket` : pointwise pullback of Poisson brackets
- `preservesPoissonBracket_id`, `preservesPoissonBracket_translation`

## iii. Table of contents

- A. The canonical symplectic form
- B. Hamiltonian vector fields and the Poisson bridge
- C. Canonical transformations (Poisson pullback)

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, Ch. 8.
* Physlib, `Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket`.
* PhyslibAlpha, `PhyslibAlpha.ClassicalMechanics.MomentMap.Basic` (`IsSymplecticForm`, `planeForm`).
-/

@[expose] public section

noncomputable section

open InnerProductSpace

namespace ClassicalMechanics

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

set_option linter.unusedSectionVars false

/-!

## A. The canonical symplectic form

-/

/-- The canonical symplectic pairing on momentum-first phase space `X × X`:
`ω((δp, δq), (δp', δq')) = ⟪δp, δq'⟫ - ⟪δp', δq⟫`. -/
def canonicalSymplectic (v w : X × X) : ℝ :=
  ⟪v.1, w.2⟫_ℝ - ⟪w.1, v.2⟫_ℝ

/-- The canonical symplectic form is alternating. -/
lemma canonicalSymplectic_self (v : X × X) : canonicalSymplectic v v = 0 := by
  simp [canonicalSymplectic]

/-- The canonical symplectic form is skew-symmetric. -/
lemma canonicalSymplectic_skew (v w : X × X) :
    canonicalSymplectic v w = -canonicalSymplectic w v := by
  simp [canonicalSymplectic]

/-- Left-linearity of the canonical symplectic pairing. -/
lemma canonicalSymplectic_add_left (v₁ v₂ w : X × X) :
    canonicalSymplectic (v₁ + v₂) w = canonicalSymplectic v₁ w + canonicalSymplectic v₂ w := by
  simp [canonicalSymplectic, inner_add_left, inner_add_right]
  abel

/-- Right-linearity of the canonical symplectic pairing. -/
lemma canonicalSymplectic_add_right (v w₁ w₂ : X × X) :
    canonicalSymplectic v (w₁ + w₂) = canonicalSymplectic v w₁ + canonicalSymplectic v w₂ := by
  simp [canonicalSymplectic, inner_add_left, inner_add_right]
  abel

/-- Homogeneity in the left slot. -/
lemma canonicalSymplectic_smul_left (c : ℝ) (v w : X × X) :
    canonicalSymplectic (c • v) w = c * canonicalSymplectic v w := by
  simp [canonicalSymplectic, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Homogeneity in the right slot. -/
lemma canonicalSymplectic_smul_right (c : ℝ) (v w : X × X) :
    canonicalSymplectic v (c • w) = c * canonicalSymplectic v w := by
  simp [canonicalSymplectic, real_inner_smul_left, real_inner_smul_right]
  ring

/-!

## B. Hamiltonian vector fields and the Poisson bridge

-/

/-- The Hamiltonian vector field of a phase-space observable in momentum-first coordinates:
`X_H(p, q) = (-∇_q H, ∇_p H)`. Its integral curves are Hamilton's equations. -/
def hamiltonianVectorField (H : X → X → ℝ) (p q : X) : X × X :=
  (-gradient (fun q' => H p q') q, gradient (fun p' => H p' q) p)

/-- Expanding the Hamiltonian vector field into position and momentum partial gradients. -/
lemma hamiltonianVectorField_eq (H : X → X → ℝ) (p q : X) :
    hamiltonianVectorField H p q =
      (-positionGradientAt H p q, momentumGradientAt H p q) :=
  rfl

/-- The Poisson bracket is minus the canonical symplectic pairing of Hamiltonian vector fields:
`{f, g} = -ω(X_f, X_g)`. -/
lemma poissonBracket_eq_neg_canonicalSymplectic (f g : X → X → ℝ) (p q : X) :
    poissonBracket f g p q =
      -canonicalSymplectic (hamiltonianVectorField f p q) (hamiltonianVectorField g p q) := by
  unfold poissonBracket hamiltonianVectorField canonicalSymplectic
  simp only [inner_neg_left]
  -- Goal: ⟨∇qf, ∇pg⟩ - ⟨∇pf, ∇qg⟩ = -(-⟨∇qf, ∇pg⟩ - ⟨-∇qg, ∇pf⟩)
  --                                 = ⟨∇qf, ∇pg⟩ - ⟨∇qg, ∇pf⟩
  -- and ⟨∇qg, ∇pf⟩ = ⟨∇pf, ∇qg⟩.
  rw [real_inner_comm (gradient (fun q' => g p q') q) (gradient (fun p' => f p' q) p)]
  ring

/-- Equivalent form: `{f, g} = ω(X_g, X_f)`. -/
lemma poissonBracket_eq_canonicalSymplectic_swap (f g : X → X → ℝ) (p q : X) :
    poissonBracket f g p q =
      canonicalSymplectic (hamiltonianVectorField g p q) (hamiltonianVectorField f p q) := by
  rw [poissonBracket_eq_neg_canonicalSymplectic, canonicalSymplectic_skew, neg_neg]

/-!

## C. Canonical transformations (Poisson pullback)

-/

/-- A phase-space map `Φ` preserves Poisson brackets at `(p, q)` when
`{f ∘ Φ, g ∘ Φ}(p, q) = {f, g}(Φ p q)` for all observables `f`, `g`. -/
def PreservesPoissonBracket (Φ : X → X → X × X) (p q : X) : Prop :=
  ∀ f g : X → X → ℝ,
    poissonBracket (fun p' q' => f (Φ p' q').1 (Φ p' q').2)
      (fun p' q' => g (Φ p' q').1 (Φ p' q').2) p q =
      poissonBracket f g (Φ p q).1 (Φ p q).2

/-- The identity map on phase space preserves Poisson brackets. -/
lemma preservesPoissonBracket_id (p q : X) :
    PreservesPoissonBracket (fun p' q' => (p', q')) p q := by
  intro f g
  rfl

/-- Translation of the domain does not change the Riesz gradient: `∇(φ ∘ (·+a)) x = ∇φ (x+a)`. -/
lemma gradient_comp_add_const (φ : X → ℝ) (x a : X) :
    gradient (fun y => φ (y + a)) x = gradient φ (x + a) := by
  simp only [gradient]
  by_cases hdiff : DifferentiableAt ℝ φ (x + a)
  · have ht : HasFDerivAt (fun y : X => y + a) (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).add_const a
    have hcomp : HasFDerivAt (fun y => φ (y + a)) (fderiv ℝ φ (x + a)) x :=
      hdiff.hasFDerivAt.comp x ht
    simp [hcomp.fderiv]
  · have hleft : ¬DifferentiableAt ℝ (fun y => φ (y + a)) x := by
      intro h
      refine hdiff ?_
      have htinv : HasFDerivAt (fun y : X => y + -a) (ContinuousLinearMap.id ℝ X) (x + a) :=
        (hasFDerivAt_id (x + a)).add_const (-a)
      have hx : x + a + -a = x := by simp [add_assoc, add_neg_cancel, add_zero]
      have hg : HasFDerivAt (fun y => φ (y + a)) (fderiv ℝ (fun y => φ (y + a)) x)
          (x + a + -a) := by
        rw [hx]; exact h.hasFDerivAt
      have hcomp : HasFDerivAt ((fun y => φ (y + a)) ∘ fun y => y + -a)
          ((fderiv ℝ (fun y => φ (y + a)) x).comp (ContinuousLinearMap.id ℝ X)) (x + a) :=
        hg.comp (x + a) htinv
      have heq : ((fun y => φ (y + a)) ∘ fun y => y + -a) = φ := by
        funext y
        simp [Function.comp_apply, add_assoc, neg_add_cancel, add_zero]
      rw [← heq]
      exact hcomp.differentiableAt
    simp [hdiff, hleft, fderiv_zero_of_not_differentiableAt]

/-- Translation of phase space by a fixed `(p₀, q₀)` preserves Poisson brackets: gradients of
pulled-back observables equal gradients of the originals at the translated point, so the bracket
pulls back. -/
lemma preservesPoissonBracket_translation (p₀ q₀ p q : X) :
    PreservesPoissonBracket (fun p' q' => (p' + p₀, q' + q₀)) p q := by
  intro f g
  unfold poissonBracket
  rw [gradient_comp_add_const (fun q' => f (p + p₀) q') q q₀,
    gradient_comp_add_const (fun p' => g p' (q + q₀)) p p₀,
    gradient_comp_add_const (fun p' => f p' (q + q₀)) p p₀,
    gradient_comp_add_const (fun q' => g (p + p₀) q') q q₀]

end ClassicalMechanics
