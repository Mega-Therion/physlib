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
Poisson brackets. Translations of phase space are canonical; the identity is canonical. The linear
90° phase rotation `(p, q) ↦ (−q, p)` preserves `ω` and is therefore canonical. Homotheties
`(p, q) ↦ (c•p, c⁻¹•q)` (`c ≠ 0`) are likewise linear-symplectic and Poisson. The type-2
generating function `S(q, P) = ⟪P, q⟫` recovers the identity transformation via
`p = ∇_q S` and `Q = ∇_P S`. Linear maps that pull `ω` back to itself compose, giving the
linear symplectic (Sp) layer in coordinates.

This file stays in the coordinate `X × X` formulation used by `PoissonBracket.lean`. The
PhyslibAlpha symplectic vector-space / moment-map API is a parallel abstraction and is not
imported here; equality with Alpha `planeForm` on `ℝ × ℝ` lives in
`PhyslibAlpha.ClassicalMechanics.MomentMap.CanonicalBridge`.

## ii. Key results

- `canonicalSymplectic` : the canonical symplectic pairing on `X × X`
- `canonicalSymplectic_self` : the form is alternating
- `canonicalSymplectic_skew` : the form is skew-symmetric
- `hamiltonianVectorField` : Hamiltonian vector field in momentum-first coordinates
- `poissonBracket_eq_neg_canonicalSymplectic` : `{f,g} = -ω(X_f, X_g)`
- `PreservesPoissonBracket` : pointwise pullback of Poisson brackets
- `preservesPoissonBracket_id`, `preservesPoissonBracket_translation`
- `IsLinearSymplectic` : linear maps with `L*ω = ω`
- `phaseRotation`, `isLinearSymplectic_phaseRotation`, `preservesPoissonBracket_phaseRotation`
- `scalingCLM`, `isLinearSymplectic_scaling`, `preservesPoissonBracket_scaling`
- `type2IdentityGenerating` : `S(q,P)=⟪P,q⟫` with `∇_q S = P`, `∇_P S = q`
- `canonicalSymplectic_nondegenerate` : `ω` is nondegenerate (Hilbert Riesz)

## iii. Table of contents

- A. The canonical symplectic form
- B. Hamiltonian vector fields and the Poisson bridge
- C. Canonical transformations (Poisson pullback)
- D. Linear symplectic maps and the phase rotation
- E. Scaling symplectic maps and the type-2 identity generator
- F. Nondegeneracy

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

/-! Nondegeneracy is deferred to §F so the bilinear lemmas stay together. -/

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

/-!

## D. Linear symplectic maps and the phase rotation

-/

/-- A continuous linear map on phase space is linear-symplectic when it pulls the canonical
symplectic form back to itself: `ω(Lv, Lw) = ω(v, w)`. -/
def IsLinearSymplectic (L : (X × X) →L[ℝ] (X × X)) : Prop :=
  ∀ v w : X × X, canonicalSymplectic (L v) (L w) = canonicalSymplectic v w

/-- The identity on phase space is linear-symplectic. -/
lemma isLinearSymplectic_id : IsLinearSymplectic (ContinuousLinearMap.id ℝ (X × X)) := by
  intro v w
  rfl

/-- Composition of linear-symplectic maps is linear-symplectic. -/
lemma isLinearSymplectic_comp {L M : (X × X) →L[ℝ] (X × X)}
    (hL : IsLinearSymplectic L) (hM : IsLinearSymplectic M) :
    IsLinearSymplectic (L.comp M) := by
  intro v w
  simp only [ContinuousLinearMap.comp_apply]
  rw [hL, hM]

/-- The 90° phase rotation `(p, q) ↦ (−q, p)` on momentum-first phase space. -/
def phaseRotation (v : X × X) : X × X :=
  (-v.2, v.1)

/-- `phaseRotation` as a continuous linear map. -/
noncomputable def phaseRotationCLM : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    (-ContinuousLinearMap.snd ℝ X X)
    (ContinuousLinearMap.fst ℝ X X)

@[simp] lemma phaseRotationCLM_apply (v : X × X) :
    phaseRotationCLM v = phaseRotation v :=
  rfl

/-- The phase rotation preserves the canonical symplectic form. -/
lemma isLinearSymplectic_phaseRotation : IsLinearSymplectic (X := X) phaseRotationCLM := by
  intro v w
  change canonicalSymplectic (phaseRotation v) (phaseRotation w) = canonicalSymplectic v w
  simp only [phaseRotation, canonicalSymplectic, inner_neg_left]
  rw [real_inner_comm v.2 w.1, real_inner_comm w.2 v.1]
  ring

/-- Negating the domain flips the sign of the Riesz gradient: `∇(φ ∘ (−·)) x = −∇φ (−x)`. -/
lemma gradient_comp_neg (φ : X → ℝ) (x : X) :
    gradient (fun y => φ (-y)) x = -gradient φ (-x) := by
  simp only [gradient]
  by_cases hdiff : DifferentiableAt ℝ φ (-x)
  · have ht : HasFDerivAt (fun y : X => -y) (-ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).neg
    have hcomp : HasFDerivAt (fun y => φ (-y))
        ((fderiv ℝ φ (-x)).comp (-ContinuousLinearMap.id ℝ X)) x :=
      hdiff.hasFDerivAt.comp x ht
    have hf : fderiv ℝ (fun y => φ (-y)) x = -fderiv ℝ φ (-x) := by
      rw [hcomp.fderiv]
      ext u
      simp
    simp [hf]
  · have hleft : ¬DifferentiableAt ℝ (fun y => φ (-y)) x := by
      intro h
      refine hdiff ?_
      have htinv : HasFDerivAt (fun y : X => -y) (-ContinuousLinearMap.id ℝ X) (-x) :=
        (hasFDerivAt_id (-x)).neg
      have hx : -(-x) = x := neg_neg x
      have hg : HasFDerivAt (fun y => φ (-y)) (fderiv ℝ (fun y => φ (-y)) x) (-(-x)) := by
        rw [hx]; exact h.hasFDerivAt
      have hcomp : HasFDerivAt ((fun y => φ (-y)) ∘ fun y => -y)
          ((fderiv ℝ (fun y => φ (-y)) x).comp (-ContinuousLinearMap.id ℝ X)) (-x) :=
        hg.comp (-x) htinv
      have heq : ((fun y => φ (-y)) ∘ fun y => -y) = φ := by
        funext y; simp [Function.comp_apply]
      rw [← heq]
      exact hcomp.differentiableAt
    simp [hdiff, hleft, fderiv_zero_of_not_differentiableAt]

/-- The phase rotation `(p, q) ↦ (−q, p)` preserves Poisson brackets. -/
lemma preservesPoissonBracket_phaseRotation (p q : X) :
    PreservesPoissonBracket (fun p' q' => (-q', p')) p q := by
  intro f g
  unfold poissonBracket
  have hqF : gradient (fun q' => f (-q') p) q = -gradient (fun m => f m p) (-q) :=
    gradient_comp_neg (fun m => f m p) q
  have hqG : gradient (fun q' => g (-q') p) q = -gradient (fun m => g m p) (-q) :=
    gradient_comp_neg (fun m => g m p) q
  simp only [hqF, hqG, inner_neg_left, inner_neg_right]
  ring

/-!

## E. Scaling symplectic maps and the type-2 identity generator

-/

/-- Scaling map `(p, q) ↦ (c • p, c⁻¹ • q)` as a continuous linear map (`c ≠ 0`). -/
noncomputable def scalingCLM (c : ℝ) (_hc : c ≠ 0) : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    (c • ContinuousLinearMap.fst ℝ X X)
    (c⁻¹ • ContinuousLinearMap.snd ℝ X X)

@[simp] lemma scalingCLM_apply (c : ℝ) (hc : c ≠ 0) (v : X × X) :
    scalingCLM c hc v = (c • v.1, c⁻¹ • v.2) :=
  rfl

/-- For `c ≠ 0`, the scaling map preserves the canonical symplectic form. -/
lemma isLinearSymplectic_scaling (c : ℝ) (hc : c ≠ 0) :
    IsLinearSymplectic (X := X) (scalingCLM c hc) := by
  intro v w
  simp only [scalingCLM_apply, canonicalSymplectic, real_inner_smul_left, real_inner_smul_right]
  field_simp [hc]

/-- Chain rule for gradients under constant scaling: `∇(φ ∘ (c • ·)) x = c • ∇φ (c • x)`. -/
lemma gradient_comp_const_smul (φ : X → ℝ) (c : ℝ) (x : X) :
    gradient (fun y => φ (c • y)) x = c • gradient φ (c • x) := by
  by_cases hc : c = 0
  · subst hc
    -- Both sides vanish: pullback is the constant `φ 0`, and `0 • ∇φ 0 = 0`.
    simp only [zero_smul, gradient, fderiv_const_apply, map_zero]
  · simp only [gradient]
    by_cases hdiff : DifferentiableAt ℝ φ (c • x)
    · have ht : HasFDerivAt (fun y : X => c • y) (c • ContinuousLinearMap.id ℝ X) x :=
        (c • ContinuousLinearMap.id ℝ X).hasFDerivAt
      have hcomp : HasFDerivAt (fun y => φ (c • y))
          ((fderiv ℝ φ (c • x)).comp (c • ContinuousLinearMap.id ℝ X)) x :=
        hdiff.hasFDerivAt.comp x ht
      have hf : fderiv ℝ (fun y => φ (c • y)) x = c • fderiv ℝ φ (c • x) := by
        rw [hcomp.fderiv]
        ext u
        simp
      simp [hf]
    · have hleft : ¬DifferentiableAt ℝ (fun y => φ (c • y)) x := by
        intro h
        refine hdiff ?_
        have htinv : HasFDerivAt (fun y : X => c⁻¹ • y) (c⁻¹ • ContinuousLinearMap.id ℝ X)
            (c • x) :=
          (c⁻¹ • ContinuousLinearMap.id ℝ X).hasFDerivAt
        have hx : c⁻¹ • (c • x) = x := by
          rw [← mul_smul, inv_mul_cancel₀ hc, one_smul]
        have hg : HasFDerivAt (fun y => φ (c • y)) (fderiv ℝ (fun y => φ (c • y)) x)
            (c⁻¹ • (c • x)) := by
          rw [hx]; exact h.hasFDerivAt
        have hcomp : HasFDerivAt ((fun y => φ (c • y)) ∘ fun y => c⁻¹ • y)
            ((fderiv ℝ (fun y => φ (c • y)) x).comp (c⁻¹ • ContinuousLinearMap.id ℝ X))
            (c • x) :=
          hg.comp (c • x) htinv
        have heq : ((fun y => φ (c • y)) ∘ fun y => c⁻¹ • y) = φ := by
          funext y
          simp [Function.comp_apply, ← mul_smul, mul_inv_cancel₀ hc, one_smul]
        rw [← heq]
        exact hcomp.differentiableAt
      simp [hdiff, hleft, fderiv_zero_of_not_differentiableAt]

/-- Scaling `(p, q) ↦ (c • p, c⁻¹ • q)` preserves Poisson brackets when `c ≠ 0`. -/
lemma preservesPoissonBracket_scaling (c : ℝ) (hc : c ≠ 0) (p q : X) :
    PreservesPoissonBracket (fun p' q' => (c • p', c⁻¹ • q')) p q := by
  intro f g
  unfold poissonBracket
  -- F(p',q') = f (c•p') (c⁻¹•q')
  have hqF : gradient (fun q' => f (c • p) (c⁻¹ • q')) q =
      c⁻¹ • gradient (fun q' => f (c • p) q') (c⁻¹ • q) :=
    gradient_comp_const_smul (fun q' => f (c • p) q') c⁻¹ q
  have hqG : gradient (fun q' => g (c • p) (c⁻¹ • q')) q =
      c⁻¹ • gradient (fun q' => g (c • p) q') (c⁻¹ • q) :=
    gradient_comp_const_smul (fun q' => g (c • p) q') c⁻¹ q
  have hpF : gradient (fun p' => f (c • p') (c⁻¹ • q)) p =
      c • gradient (fun p' => f p' (c⁻¹ • q)) (c • p) :=
    gradient_comp_const_smul (fun p' => f p' (c⁻¹ • q)) c p
  have hpG : gradient (fun p' => g (c • p') (c⁻¹ • q)) p =
      c • gradient (fun p' => g p' (c⁻¹ • q)) (c • p) :=
    gradient_comp_const_smul (fun p' => g p' (c⁻¹ • q)) c p
  simp only [hqF, hqG, hpF, hpG, real_inner_smul_left, real_inner_smul_right]
  field_simp [hc]

/-- Type-2 generating function of the identity: `S(q, P) = ⟪P, q⟫`. -/
def type2IdentityGenerating (q P : X) : ℝ :=
  ⟪P, q⟫_ℝ

/-- Type-2 relation `p = ∇_q S`: for the identity generator, `∇_q S(·, P) = P`. -/
lemma type2IdentityGenerating_grad_q (q P : X) :
    gradient (fun q' => type2IdentityGenerating q' P) q = P :=
  (hasGradientAt_inner_left P q).gradient

/-- Type-2 relation `Q = ∇_P S`: for the identity generator, `∇_P S(q, ·) = q`. -/
lemma type2IdentityGenerating_grad_P (q P : X) :
    gradient (fun P' => type2IdentityGenerating q P') P = q :=
  (hasGradientAt_inner_right q P).gradient

/-- The type-2 identity generator induces the identity point transformation
`(p, q) = (P, Q)` with `p = ∇_q S` and `Q = ∇_P S`. -/
lemma type2IdentityGenerating_induces_id (q P : X) :
    gradient (fun q' => type2IdentityGenerating q' P) q = P ∧
      gradient (fun P' => type2IdentityGenerating q P') P = q :=
  ⟨type2IdentityGenerating_grad_q q P, type2IdentityGenerating_grad_P q P⟩

/-!

## F. Nondegeneracy

-/

/-- The canonical symplectic form is nondegenerate on the right: if `ω(v, ·) = 0` then `v = 0`.
Uses Hilbert nondegeneracy of the real inner product (`inner_self_eq_zero`). -/
lemma canonicalSymplectic_nondegenerate (v : X × X)
    (h : ∀ w, canonicalSymplectic v w = 0) : v = 0 := by
  have hp : ⟪v.1, v.1⟫_ℝ = 0 := by
    have := h (0, v.1)
    -- ⟨v.1, v.1⟩ - ⟨0, v.2⟩ = ⟨v.1, v.1⟩
    simpa [canonicalSymplectic, inner_zero_left] using this
  have hq : ⟪v.2, v.2⟫_ℝ = 0 := by
    have := h (v.2, 0)
    -- ⟨v.1, 0⟩ - ⟨v.2, v.2⟩ = -⟨v.2, v.2⟩
    simp only [canonicalSymplectic, inner_zero_right, zero_sub] at this
    exact neg_eq_zero.mp this
  exact Prod.ext (inner_self_eq_zero.mp hp) (inner_self_eq_zero.mp hq)

/-- Left nondegeneracy: if `ω(·, w) = 0` then `w = 0`. -/
lemma canonicalSymplectic_nondegenerate_left (w : X × X)
    (h : ∀ v, canonicalSymplectic v w = 0) : w = 0 := by
  refine canonicalSymplectic_nondegenerate w fun v => ?_
  have := h v
  rw [canonicalSymplectic_skew v w, neg_eq_zero] at this
  exact this

end ClassicalMechanics
