/-
Copyright (c) 2026 R. W. Yett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R. W. Yett
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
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
`p = ∇_q S` and `Q = ∇_P S`. More generally `S(q, P) = ⟪P, A q⟫` has
`p = ∇_q S` (Riesz dual of `P ∘ A`) and `Q = A q`. Simultaneous orthogonal rotations
`(p, q) ↦ (A p, A q)`
(`A` a linear isometry equivalence) are linear-symplectic and Poisson. Linear maps that
pull `ω` back to itself compose, giving the linear symplectic (Sp) layer in coordinates.

Type-2 shears close the next Sp generator: `S(q, P) = ⟪P, q⟫ + W(q)` yields
`p = P + ∇W(q)` and `Q = q`, hence `(p, q) ↦ (p − ∇W(q), q)`. For the quadratic
potential `W(q) = ½⟪B q, q⟫` with `B` symmetric, this is the linear shear
`(p, q) ↦ (p − B q, q)`, which preserves `ω`. Joint Fréchet differentiability of an
observable (weaker than `ContDiff ℝ 1`) unlocks the coupled q-chain rule for the shear;
the ContDiff-1 statement is the smooth special case. A full `PreservesPoissonBracket`
(∀ observables, no differentiability gate) is false for the shear: separate partials do
not imply joint Fréchet, so the pointwise partial-only chain rule fails in general.

The cotangent lift of a configuration equivalence `A : X ≃L[ℝ] X` is the Sp map
`(p, q) ↦ ((A.symm)† p, A q)`, induced by the type-2 generator `S(q,P)=⟪P, A q⟫` when `A`
is invertible. Its factors act separately on `p` and `q`, so the full
`PreservesPoissonBracket` API applies (no ContDiff gate). When `A` is a linear isometry
equivalence this recovers simultaneous rotation.

The linear Sp layer is closed under composition and under right inverses: if `L` is Sp and
`L ∘ M = id`, then `M` is Sp. Consequently each generator has an Sp inverse — phase
rotation has order 4, scaling at `c` inverts by scaling at `c⁻¹`, the shear by `-B`, and
the cotangent lift of `A` by the cotangent lift of `A.symm`. These inverses package as
`ContinuousLinearEquiv`s (`phaseRotationCLE`, `scalingCLE`, `linearShearCLE`,
`cotangentLiftCLE`) whose underlying maps are Sp, so the generator family lives in the
linear symplectic group in coordinates. Every Sp CLE pulls Poisson brackets back at
points where the observables are jointly Fréchet differentiable (`X_{H∘L} = L⁻¹ X_H∘L`
via `ω(X_H,·) = −dH`), and the linear shear is the special case `linearShearCLE`.

A general type-2 generating function `S(q, P)` packages the special cases above: the fibre
map `(q, P) ↦ (p, Q) = (∇_q S, ∇_P S)` recovers old momentum and new position. On the
`(q, P)` chart the Liouville pairing `⟪p, δq⟫ − ⟪P, δQ⟫` equals the differential of the
gauge `S − ⟪P, Q⟫` whenever `S` is `ContDiff ℝ 2` — the classical exactness criterion that
type-2 generators induce canonical transformations (Arnold, Ch. 9). Identity, linear, and
shear generators are the fibre-map specialisations already treated above. When the fibre
derivative at a point is a continuous linear equivalence, the inverse-function theorem
supplies a local C¹ diffeomorphism — the local type-2 ⇒ CT bridge.

The linear Sp maps that admit continuous linear inverses form a group under composition
(`LinearSymplecticCLE`), the coordinate model of Sp(X×X). Generator CLEs are members.
The linear shear's Poisson pullback is sealed at the sharp DifferentiableAt gate: the
unguarded `PreservesPoissonBracket` (∀ observables, no differentiability hypothesis) is
not the correct statement, because separate partials do not imply joint Fréchet.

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
- `type2LinearGenerating` : `S(q,P)=⟪P, A q⟫` with `∇_q S` = Riesz dual of `P∘A`, `∇_P S = A q`
- `simultaneousIsometryCLM`, `isLinearSymplectic_simultaneousIsometry`,
  `preservesPoissonBracket_simultaneousIsometry`
- `canonicalSymplectic_nondegenerate` : `ω` is nondegenerate (Hilbert Riesz)
- `type2ShearGenerating` : `S=⟪P,q⟫+W(q)` with `∇_q S = P+∇W`, `∇_P S = q`
- `type2QuadraticPotential`, `linearShearCLM`, `isLinearSymplectic_linearShear`
- `gradient_linearShear_q`, `poissonBracket_pullback_linearShear` : DifferentiableAt shear CT
- `cotangentLiftCLM`, `isLinearSymplectic_cotangentLift`,
  `preservesPoissonBracket_cotangentLift` : Sp point transformations
- `isLinearSymplectic_of_right_inverse` : Sp closed under right inverses
- generator inverses: phase rotation order 4, scaling `c⁻¹`, cotangent lift of `A.symm`
- `phaseRotationCLE`, `scalingCLE`, `linearShearCLE`, `cotangentLiftCLE` : Sp as CLEs
- `phaseGradient`, `hamiltonianVectorField_eq_phaseRotation_phaseGradient`
- `poissonBracket_pullback_isLinearSymplectic_CLE` : Sp CLE Poisson under DifferentiableAt
- `type2P`, `type2Q`, `type2FibreMap`, `type2Gauge` : general type-2 fibre / gauge
- `differentiable_type2P`, `differentiable_type2Q` : ContDiff-2 fibre differentiability
- `type2_liouville_exact` : ContDiff-2 exactness criterion for type-2 CTs
- `contDiff_type2FibreMap`, `type2FibreLocalHomeomorph` : IFT local C¹ diffeomorphism
- `IsLinearSymplecticCLE`, `LinearSymplecticCLE` : Sp as a group of CLEs
- `preservesPoissonBracket_linearShear_differentiableAt` : shear sealed at DifferentiableAt

## iii. Table of contents

- A. The canonical symplectic form
- B. Hamiltonian vector fields and the Poisson bridge
- C. Canonical transformations (Poisson pullback)
- D. Linear symplectic maps and the phase rotation
- E. Scaling symplectic maps and the type-2 identity generator
- F. Nondegeneracy
- G. Type-2 linear generators and simultaneous isometries
- H. Type-2 shears and linear shears in Sp
- I. ContDiff / DifferentiableAt Poisson pullback of the linear shear
- J. Cotangent lifts of configuration equivalences
- K. Sp inverses for the linear generator family
- L. Linear Sp generators as continuous linear equivalences
- M. Sp CLE Poisson pullback via phase gradient / HVF
- N. General type-2 generating functions (Liouville exactness)
- O. Type-2 fibre IFT (local C¹ diffeomorphism)
- P. Linear symplectic group of continuous linear equivalences
- Q. Shear Poisson pullback sealed at DifferentiableAt

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, Ch. 8–9.
* Physlib, `Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket`.
* PhyslibAlpha, `PhyslibAlpha.ClassicalMechanics.MomentMap.Basic` (`IsSymplecticForm`, `planeForm`).
-/

@[expose] public section

noncomputable section

open InnerProductSpace
open scoped InnerProduct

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

/-!

## G. Type-2 linear generators and simultaneous isometries

-/

/-- Type-2 generating function for a continuous linear map `A`: `S(q, P) = ⟪P, A q⟫`.
Specialises to `type2IdentityGenerating` when `A = id`. The type-2 relations are
`p = ∇_q S` (Riesz adjoint of `A` applied to `P`) and `Q = ∇_P S = A q`. -/
def type2LinearGenerating (A : X →L[ℝ] X) (q P : X) : ℝ :=
  ⟪P, A q⟫_ℝ

/-- Type-2 relation `p = ∇_q S`: the q-gradient is the Riesz representative of `P ∘ A`. -/
lemma type2LinearGenerating_grad_q (A : X →L[ℝ] X) (q P : X) :
    gradient (fun q' => type2LinearGenerating A q' P) q =
      (InnerProductSpace.toDual ℝ X).symm ((InnerProductSpace.toDual ℝ X P).comp A) := by
  have h : HasFDerivAt (fun q' => type2LinearGenerating A q' P)
      ((InnerProductSpace.toDual ℝ X P).comp A) q := by
    simp only [type2LinearGenerating]
    exact (InnerProductSpace.toDual ℝ X P).hasFDerivAt.comp q A.hasFDerivAt
  simp only [gradient, h.fderiv]

/-- Type-2 relation `Q = ∇_P S`: `∇_P S(q, ·) = A q`. -/
lemma type2LinearGenerating_grad_P (A : X →L[ℝ] X) (q P : X) :
    gradient (fun P' => type2LinearGenerating A q P') P = A q := by
  simp only [type2LinearGenerating]
  exact (hasGradientAt_inner_right (A q) P).gradient

/-- Identity generator is the linear generator at `ContinuousLinearMap.id`. -/
lemma type2IdentityGenerating_eq_linear :
    type2IdentityGenerating (X := X) = type2LinearGenerating (ContinuousLinearMap.id ℝ X) :=
  rfl

/-- Simultaneous action of a linear isometry equivalence on momentum-first phase space:
`(p, q) ↦ (A p, A q)`. Uses `toContinuousLinearEquiv` (not `LinearMap.toContinuousLinearMap`,
which demands `FiniteDimensional`). -/
noncomputable def simultaneousIsometryCLM (A : X ≃ₗᵢ[ℝ] X) : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    ((A.toContinuousLinearEquiv : X →L[ℝ] X).comp (ContinuousLinearMap.fst ℝ X X))
    ((A.toContinuousLinearEquiv : X →L[ℝ] X).comp (ContinuousLinearMap.snd ℝ X X))

@[simp] lemma simultaneousIsometryCLM_apply (A : X ≃ₗᵢ[ℝ] X) (v : X × X) :
    simultaneousIsometryCLM A v = (A v.1, A v.2) :=
  rfl

/-- Simultaneous isometries preserve the canonical symplectic form. -/
lemma isLinearSymplectic_simultaneousIsometry (A : X ≃ₗᵢ[ℝ] X) :
    IsLinearSymplectic (X := X) (simultaneousIsometryCLM A) := by
  intro v w
  simp only [simultaneousIsometryCLM_apply, canonicalSymplectic]
  rw [A.inner_map_map, A.inner_map_map]

/-- For a linear isometry equivalence, `⟪w, A v⟫ = ⟪A.symm w, v⟫`. -/
lemma linearIsometryEquiv_inner_symm_left (A : X ≃ₗᵢ[ℝ] X) (w v : X) :
    ⟪w, A v⟫_ℝ = ⟪A.symm w, v⟫_ℝ := by
  rw [← A.inner_map_map (A.symm w) v, A.apply_symm_apply]

/-- Chain rule for gradients under a linear isometry equivalence:
`∇(φ ∘ A) x = A.symm (∇φ (A x))`. -/
lemma gradient_comp_linearIsometryEquiv (φ : X → ℝ) (A : X ≃ₗᵢ[ℝ] X) (x : X) :
    gradient (fun y => φ (A y)) x = A.symm (gradient φ (A x)) := by
  let Ac : X →L[ℝ] X := A.toContinuousLinearEquiv
  let As : X →L[ℝ] X := A.symm.toContinuousLinearEquiv
  by_cases hdiff : DifferentiableAt ℝ φ (A x)
  · have hA : HasFDerivAt (fun y : X => (A : X → X) y) Ac x := Ac.hasFDerivAt
    have hcomp : HasFDerivAt (fun y => φ (A y)) ((fderiv ℝ φ (A x)).comp Ac) x :=
      hdiff.hasFDerivAt.comp x hA
    refine ext_inner_right (𝕜 := ℝ) fun v => ?_
    simp only [gradient]
    rw [hcomp.fderiv, toDual_symm_apply, ContinuousLinearMap.comp_apply]
    -- LHS: fderivφ (Ac v); RHS: ⟪A.symm (∇φ), v⟫ = ⟪∇φ, A v⟫ = fderivφ (A v)
    change (fderiv ℝ φ (A x)) (A v) = _
    rw [← linearIsometryEquiv_inner_symm_left, toDual_symm_apply]
  · have hleft : ¬DifferentiableAt ℝ (fun y => φ (A y)) x := by
      intro h
      refine hdiff ?_
      have htinv : HasFDerivAt (fun y : X => A.symm y) As (A x) := As.hasFDerivAt
      have hx : A.symm (A x) = x := A.symm_apply_apply x
      have hg : HasFDerivAt (fun y => φ (A y)) (fderiv ℝ (fun y => φ (A y)) x)
          (A.symm (A x)) := by
        rw [hx]; exact h.hasFDerivAt
      have hcomp : HasFDerivAt ((fun y => φ (A y)) ∘ fun y => A.symm y)
          ((fderiv ℝ (fun y => φ (A y)) x).comp As) (A x) :=
        hg.comp (A x) htinv
      have heq : ((fun y => φ (A y)) ∘ fun y => A.symm y) = φ := by
        funext y; simp [Function.comp_apply]
      rw [← heq]
      exact hcomp.differentiableAt
    simp only [gradient]
    rw [fderiv_zero_of_not_differentiableAt hleft, fderiv_zero_of_not_differentiableAt hdiff,
      map_zero, map_zero]

/-- Simultaneous isometries preserve Poisson brackets. -/
lemma preservesPoissonBracket_simultaneousIsometry (A : X ≃ₗᵢ[ℝ] X) (p q : X) :
    PreservesPoissonBracket (fun p' q' => (A p', A q')) p q := by
  intro f g
  unfold poissonBracket
  have hqF : gradient (fun q' => f (A p) (A q')) q =
      A.symm (gradient (fun q' => f (A p) q') (A q)) :=
    gradient_comp_linearIsometryEquiv (fun q' => f (A p) q') A q
  have hqG : gradient (fun q' => g (A p) (A q')) q =
      A.symm (gradient (fun q' => g (A p) q') (A q)) :=
    gradient_comp_linearIsometryEquiv (fun q' => g (A p) q') A q
  have hpF : gradient (fun p' => f (A p') (A q)) p =
      A.symm (gradient (fun p' => f p' (A q)) (A p)) :=
    gradient_comp_linearIsometryEquiv (fun p' => f p' (A q)) A p
  have hpG : gradient (fun p' => g (A p') (A q)) p =
      A.symm (gradient (fun p' => g p' (A q)) (A p)) :=
    gradient_comp_linearIsometryEquiv (fun p' => g p' (A q)) A p
  simp only [hqF, hqG, hpF, hpG]
  rw [A.symm.inner_map_map, A.symm.inner_map_map]

/-!

## H. Type-2 shears and linear shears in Sp

-/

/-- Type-2 shear generating function: `S(q, P) = ⟪P, q⟫ + W(q)`. -/
def type2ShearGenerating (W : X → ℝ) (q P : X) : ℝ :=
  ⟪P, q⟫_ℝ + W q

/-- Type-2 relation `p = ∇_q S` under `HasGradientAt W`:
`HasGradientAt (S(·,P)) (P + w)`. -/
lemma hasGradientAt_type2ShearGenerating_q (W : X → ℝ) (w : X) (q P : X)
    (hW : HasGradientAt W w q) :
    HasGradientAt (fun q' => type2ShearGenerating W q' P) (P + w) q := by
  simpa [type2ShearGenerating] using (hasGradientAt_inner_left P q).add hW

/-- When `W` is differentiable at `q`, `∇_q S = P + ∇W`. -/
lemma type2ShearGenerating_grad_q (W : X → ℝ) (q P : X) (hW : DifferentiableAt ℝ W q) :
    gradient (fun q' => type2ShearGenerating W q' P) q = P + gradient W q :=
  (hasGradientAt_type2ShearGenerating_q W (gradient W q) q P
    hW.hasFDerivAt.hasGradientAt).gradient

/-- Type-2 relation `Q = ∇_P S`: `∇_P S(q, ·) = q` (independent of `W`). -/
lemma type2ShearGenerating_grad_P (W : X → ℝ) (q P : X) :
    gradient (fun P' => type2ShearGenerating W q P') P = q := by
  have hWconst : HasGradientAt (fun _ : X => W q) (0 : X) P := hasGradientAt_const P (W q)
  have h : HasGradientAt (fun P' => type2ShearGenerating W q P') q P := by
    simpa [type2ShearGenerating, add_zero] using (hasGradientAt_inner_right q P).add hWconst
  exact h.gradient

/-- The type-2 shear induces `p = P + ∇W(q)` and `Q = q` when `W` is differentiable. -/
lemma type2ShearGenerating_induces_shear (W : X → ℝ) (q P : X) (hW : DifferentiableAt ℝ W q) :
    gradient (fun q' => type2ShearGenerating W q' P) q = P + gradient W q ∧
      gradient (fun P' => type2ShearGenerating W q P') P = q :=
  ⟨type2ShearGenerating_grad_q W q P hW, type2ShearGenerating_grad_P W q P⟩

/-- Identity generator is the shear generator at `W = 0`. -/
lemma type2IdentityGenerating_eq_shear_zero :
    type2IdentityGenerating (X := X) = type2ShearGenerating (fun _ => (0 : ℝ)) := by
  funext q P
  simp [type2IdentityGenerating, type2ShearGenerating]

/-- Quadratic potential `W(q) = ½⟪B q, q⟫` for a continuous linear map `B`. -/
def type2QuadraticPotential (B : X →L[ℝ] X) (q : X) : ℝ :=
  (1 / 2 : ℝ) * ⟪B q, q⟫_ℝ

/-- For symmetric `B`, `∇ (½⟪B ·, ·⟫) = B`. -/
lemma type2QuadraticPotential_grad (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (q : X) :
    gradient (type2QuadraticPotential B) q = B q := by
  have hfull : HasFDerivAt (fun y : X => ⟪B y, y⟫_ℝ)
      ((fderivInnerCLM ℝ (B q, q)).comp (B.prod (ContinuousLinearMap.id ℝ X))) q :=
    B.hasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id q)
  have hhalf : HasFDerivAt (fun y : X => (1 / 2 : ℝ) * ⟪B y, y⟫_ℝ)
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (B q, q)).comp (B.prod (ContinuousLinearMap.id ℝ X))) q :=
    hfull.const_smul (1 / 2 : ℝ)
  have hgrad : HasGradientAt (type2QuadraticPotential B)
      ((InnerProductSpace.toDual ℝ X).symm ((InnerProductSpace.toDual ℝ X) (B q))) q := by
    refine (show HasFDerivAt (type2QuadraticPotential B)
        ((InnerProductSpace.toDual ℝ X) (B q)) q from ?_).hasGradientAt
    convert hhalf using 1
    · funext y; rfl
    · ext v
      -- Goal: toDual(Bq) v = (1/2) * (⟪Bq,v⟫ + ⟪Bv,q⟫)
      have hs : ⟪B v, q⟫_ℝ = ⟪v, B q⟫_ℝ := hB.apply_clm v q
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, hs]
      -- LHS after convert orientation may be toDual(Bq) v; RHS is (1/2)(⟪Bq,v⟫+⟪v,Bq⟫)
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm (B q) v]
      ring
  simpa using hgrad.gradient

/-- Linear shear `(p, q) ↦ (p − B q, q)` as a continuous linear map. -/
noncomputable def linearShearCLM (B : X →L[ℝ] X) : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ X X - B.comp (ContinuousLinearMap.snd ℝ X X))
    (ContinuousLinearMap.snd ℝ X X)

@[simp] lemma linearShearCLM_apply (B : X →L[ℝ] X) (v : X × X) :
    linearShearCLM B v = (v.1 - B v.2, v.2) :=
  rfl

/-- For symmetric `B`, the linear shear preserves the canonical symplectic form. -/
lemma isLinearSymplectic_linearShear (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) :
    IsLinearSymplectic (X := X) (linearShearCLM B) := by
  intro v w
  simp only [linearShearCLM_apply, canonicalSymplectic, inner_sub_left]
  rw [hB.apply_clm v.2 w.2, real_inner_comm (B w.2) v.2]
  ring

/-- Quadratic type-2 shear `S(q,P) = ⟪P,q⟫ + ½⟪B q, q⟫` induces the linear shear
`(P, Q) = (p − B q, q)` when `B` is symmetric. -/
lemma type2QuadraticShear_induces_linearShear (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (q P : X) :
    gradient (fun q' => type2ShearGenerating (type2QuadraticPotential B) q' P) q =
        P + B q ∧
      gradient (fun P' => type2ShearGenerating (type2QuadraticPotential B) q P') P = q ∧
      linearShearCLM B (P + B q, q) = (P, q) := by
  refine ⟨?_, type2ShearGenerating_grad_P _ q P, ?_⟩
  · have hW : DifferentiableAt ℝ (type2QuadraticPotential B) q := by
      -- Continuous linear quadratic forms are C∞; use the gradient lemma's fderiv path.
      have := type2QuadraticPotential_grad B hB q
      -- Differentiability: `HasGradientAt` of the potential.
      have hfull : HasFDerivAt (fun y : X => ⟪B y, y⟫_ℝ)
          ((fderivInnerCLM ℝ (B q, q)).comp (B.prod (ContinuousLinearMap.id ℝ X))) q :=
        B.hasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id q)
      exact (hfull.const_smul (1 / 2 : ℝ)).differentiableAt
    rw [type2ShearGenerating_grad_q _ q P hW, type2QuadraticPotential_grad B hB q]
  · simp [linearShearCLM_apply]

/-!

## I. DifferentiableAt Poisson pullback of the linear shear

-/

/-- Chain rule for the q-gradient of a shear pullback under joint differentiability:
`∇_q (φ(p−B q', q')) = ∂q φ − B (∂p φ)` at `(p−B q, q)` when `B` is symmetric. -/
lemma gradient_linearShear_q (φ : X → X → ℝ) (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (p q : X)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (p - B q, q)) :
    gradient (fun q' => φ (p - B q') q') q =
      gradient (fun q' => φ (p - B q) q') q -
        B (gradient (fun p' => φ p' q) (p - B q)) := by
  set M : X → X × X := fun q' => (p - B q', q') with hMdef
  set M' : X →L[ℝ] X × X := (-B).prod (ContinuousLinearMap.id ℝ X)
  have hfun : (fun q' => φ (p - B q') q') = Function.uncurry φ ∘ M := by
    funext x; rfl
  have hM : HasFDerivAt M M' q := by
    have hfst : HasFDerivAt (fun q' : X => p - B q') (-B) q := by
      convert (hasFDerivAt_const (c := p) q).sub B.hasFDerivAt
      ext x; simp
    exact hfst.prodMk (hasFDerivAt_id q)
  have hφM : HasFDerivAt (Function.uncurry φ)
      (fderiv ℝ (Function.uncurry φ) (M q)) (M q) := by
    convert hφ.hasFDerivAt
  have hcomp : HasFDerivAt (Function.uncurry φ ∘ M)
      ((fderiv ℝ (Function.uncurry φ) (M q)).comp M') q :=
    hφM.comp q hM
  refine ext_inner_right (𝕜 := ℝ) fun v => ?_
  have hMq : M q = (p - B q, q) := by simp [M]
  have hM'v : M' v = (-B v, v) := rfl
  have hsym : ⟪B (gradient (fun p' => φ p' q) (p - B q)), v⟫_ℝ =
      ⟪gradient (fun p' => φ p' q) (p - B q), B v⟫_ℝ :=
    hB.apply_clm _ v
  -- Left: ⟪∇ pullback, v⟫ = (fderiv (uncurry ∘ M) q) v = fderiv(uncurry)(M q) (M' v)
  have hL : ⟪gradient (fun q' => φ (p - B q') q') q, v⟫_ℝ =
      (fderiv ℝ (Function.uncurry φ) (M q)) (M' v) := by
    simp only [gradient, toDual_symm_apply, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  -- Right: ⟪∂q − B ∂p, v⟫ = ⟪∂q, v⟫ − ⟪∂p, B v⟫
  have hR : ⟪gradient (fun q' => φ (p - B q) q') q -
        B (gradient (fun p' => φ p' q) (p - B q)), v⟫_ℝ =
      (fderiv ℝ (fun x => φ (p - B q) x) q) v -
        (fderiv ℝ (fun x => φ x q) (p - B q)) (B v) := by
    simp only [inner_sub_left]
    congr 1
    · simp only [gradient, toDual_symm_apply]
    · -- ⟪B (∇∂p), v⟫ = ⟪∇∂p, B v⟫ = (fderiv ∂p)(B v)
      rw [hsym]
      simp only [gradient, toDual_symm_apply]

  -- Bridge via fderiv_uncurry (notation ↿φ = Function.uncurry φ)
  have hfd := fderiv_uncurry φ (p - B q, q) (-B v, v) hφ
  rw [hL, hR, hM'v, hMq]
  -- Align Function.uncurry with ↿; rewrite `∂p(-Bv) = -∂p(Bv)`
  convert hfd using 1
  · rfl
  · simp [map_neg, sub_eq_add_neg, add_comm]

/-- Poisson pullback under the linear shear for jointly Fréchet-differentiable observables.
Weaker than the former `ContDiff ℝ 1` gate: only `DifferentiableAt` of each uncurry at the
image point is required. -/
lemma poissonBracket_pullback_linearShear (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (p q : X)
    (f g : X → X → ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p - B q, q))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (p - B q, q)) :
    poissonBracket (fun p' q' => f (p' - B q') q') (fun p' q' => g (p' - B q') q') p q =
      poissonBracket f g (p - B q) q := by
  unfold poissonBracket
  have hpF : gradient (fun p' => f (p' - B q) q) p =
      gradient (fun m => f m q) (p - B q) := by
    simpa [sub_eq_add_neg] using gradient_comp_add_const (fun m => f m q) p (-B q)
  have hpG : gradient (fun p' => g (p' - B q) q) p =
      gradient (fun m => g m q) (p - B q) := by
    simpa [sub_eq_add_neg] using gradient_comp_add_const (fun m => g m q) p (-B q)
  have hqF := gradient_linearShear_q f B hB p q hf
  have hqG := gradient_linearShear_q g B hB p q hg
  simp only [hpF, hpG, hqF, hqG, inner_sub_left, inner_sub_right]
  have hsym : ⟪B (gradient (fun p' => f p' q) (p - B q)),
        gradient (fun p' => g p' q) (p - B q)⟫_ℝ =
      ⟪gradient (fun p' => f p' q) (p - B q),
        B (gradient (fun p' => g p' q) (p - B q))⟫_ℝ :=
    hB.apply_clm _ _
  rw [hsym]
  ring

/-- ContDiff-1 special case of `poissonBracket_pullback_linearShear`. -/
lemma poissonBracket_pullback_linearShear_contDiff (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (p q : X)
    (f g : X → X → ℝ) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    poissonBracket (fun p' q' => f (p' - B q') q') (fun p' q' => g (p' - B q') q') p q =
      poissonBracket f g (p - B q) q :=
  poissonBracket_pullback_linearShear B hB p q f g
    hf.differentiable_one.differentiableAt hg.differentiable_one.differentiableAt

/-- `linearShearCLM B` and `linearShearCLM (-B)` are mutual inverses. -/
lemma linearShearCLM_comp_neg (B : X →L[ℝ] X) (v : X × X) :
    linearShearCLM (-B) (linearShearCLM B v) = v := by
  ext <;> simp [linearShearCLM_apply, sub_eq_add_neg, add_assoc, add_zero]

lemma linearShearCLM_neg_comp (B : X →L[ℝ] X) (v : X × X) :
    linearShearCLM B (linearShearCLM (-B) v) = v := by
  ext <;> simp [linearShearCLM_apply, sub_eq_add_neg, add_assoc, add_zero]



/-- Negating a symmetric operator preserves symmetry. -/
lemma isSymmetric_neg (B : X →L[ℝ] X) (hB : (B : X →ₗ[ℝ] X).IsSymmetric) :
    ((-B : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric := by
  intro x y
  simpa [neg_apply, inner_neg_left, inner_neg_right] using congrArg Neg.neg (hB.apply_clm x y)

/-- The inverse shear `linearShearCLM (-B)` is linear-symplectic when `B` is symmetric. -/
lemma isLinearSymplectic_linearShear_neg (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) :
    IsLinearSymplectic (X := X) (linearShearCLM (-B)) :=
  isLinearSymplectic_linearShear (-B) (isSymmetric_neg B hB)

/-!

## J. Cotangent lifts of configuration equivalences

-/

/-- Cotangent lift of a configuration equivalence `A : X ≃L[ℝ] X`:
`(p, q) ↦ ((A.symm)† p, A q)`. Induced by type-2 `S(q,P)=⟪P, A q⟫` when `A` is invertible. -/
noncomputable def cotangentLiftCLM (A : X ≃L[ℝ] X) : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    (((A.symm : X →L[ℝ] X).adjoint).comp (ContinuousLinearMap.fst ℝ X X))
    ((A : X →L[ℝ] X).comp (ContinuousLinearMap.snd ℝ X X))

@[simp] lemma cotangentLiftCLM_apply (A : X ≃L[ℝ] X) (v : X × X) :
    cotangentLiftCLM A v = ((A.symm : X →L[ℝ] X).adjoint v.1, A v.2) :=
  rfl

/-- The cotangent lift preserves the canonical symplectic form. -/
lemma isLinearSymplectic_cotangentLift (A : X ≃L[ℝ] X) :
    IsLinearSymplectic (X := X) (cotangentLiftCLM A) := by
  intro v w
  simp only [cotangentLiftCLM_apply, canonicalSymplectic]
  -- ⟨A.symm† v₁, A w₂⟩ − ⟨A.symm† w₁, A v₂⟩ = ⟨v₁, A.symm (A w₂)⟩ − ⟨w₁, A.symm (A v₂)⟩
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp [ContinuousLinearEquiv.symm_apply_apply]

/-- Chain rule: `∇(φ ∘ A) x = A† (∇φ (A x))` for a continuous linear equivalence. -/
lemma gradient_comp_continuousLinearEquiv (φ : X → ℝ) (A : X ≃L[ℝ] X) (x : X) :
    gradient (fun y => φ (A y)) x =
      (A : X →L[ℝ] X).adjoint (gradient φ (A x)) := by
  let Ac : X →L[ℝ] X := A
  let As : X →L[ℝ] X := A.symm
  by_cases hdiff : DifferentiableAt ℝ φ (A x)
  · have hA : HasFDerivAt (fun y : X => (A : X → X) y) Ac x := Ac.hasFDerivAt
    have hcomp : HasFDerivAt (fun y => φ (A y)) ((fderiv ℝ φ (A x)).comp Ac) x :=
      hdiff.hasFDerivAt.comp x hA
    refine ext_inner_right (𝕜 := ℝ) fun v => ?_
    simp only [gradient]
    rw [hcomp.fderiv, toDual_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, toDual_symm_apply]
  · have hleft : ¬DifferentiableAt ℝ (fun y => φ (A y)) x := by
      intro h
      refine hdiff ?_
      have htinv : HasFDerivAt (fun y : X => A.symm y) As (A x) := As.hasFDerivAt
      have hx : A.symm (A x) = x := A.symm_apply_apply x
      have hg : HasFDerivAt (fun y => φ (A y)) (fderiv ℝ (fun y => φ (A y)) x)
          (A.symm (A x)) := by
        rw [hx]; exact h.hasFDerivAt
      have hcomp : HasFDerivAt ((fun y => φ (A y)) ∘ fun y => A.symm y)
          ((fderiv ℝ (fun y => φ (A y)) x).comp As) (A x) :=
        hg.comp (A x) htinv
      have heq : ((fun y => φ (A y)) ∘ fun y => A.symm y) = φ := by
        funext y; simp [Function.comp_apply]
      rw [← heq]
      exact hcomp.differentiableAt
    simp only [gradient]
    rw [fderiv_zero_of_not_differentiableAt hleft, fderiv_zero_of_not_differentiableAt hdiff,
      map_zero, map_zero]

/-- `(A.symm)† ∘ A† = id` and `A† ∘ (A.symm)† = id`. -/
lemma adjoint_symm_comp_adjoint (A : X ≃L[ℝ] X) (z : X) :
    (A.symm : X →L[ℝ] X).adjoint ((A : X →L[ℝ] X).adjoint z) = z := by
  have hid : (A : X →L[ℝ] X).comp (A.symm : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X := by
    ext x; simp
  have h := congrArg ContinuousLinearMap.adjoint hid
  -- (A ∘ A.symm)† = A.symm† ∘ A†
  rw [ContinuousLinearMap.adjoint_comp] at h
  simpa [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_apply] using
    congrArg (fun M : X →L[ℝ] X => M z) h

lemma adjoint_comp_adjoint_symm (A : X ≃L[ℝ] X) (z : X) :
    (A : X →L[ℝ] X).adjoint ((A.symm : X →L[ℝ] X).adjoint z) = z := by
  have hid : (A.symm : X →L[ℝ] X).comp (A : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X := by
    ext x; simp
  have h := congrArg ContinuousLinearMap.adjoint hid
  rw [ContinuousLinearMap.adjoint_comp] at h
  simpa [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_apply] using
    congrArg (fun M : X →L[ℝ] X => M z) h

/-- Chain rule for the momentum factor `(A.symm)†`:
`∇(φ ∘ (A.symm)†) x = A.symm (∇φ ((A.symm)† x))`. -/
lemma gradient_comp_adjoint_symm (φ : X → ℝ) (A : X ≃L[ℝ] X) (x : X) :
    gradient (fun y => φ ((A.symm : X →L[ℝ] X).adjoint y)) x =
      A.symm (gradient φ ((A.symm : X →L[ℝ] X).adjoint x)) := by
  let L : X →L[ℝ] X := (A.symm : X →L[ℝ] X).adjoint
  let Linv : X →L[ℝ] X := (A : X →L[ℝ] X).adjoint
  by_cases hdiff : DifferentiableAt ℝ φ (L x)
  · have hL : HasFDerivAt (fun y : X => L y) L x := L.hasFDerivAt
    have hcomp : HasFDerivAt (fun y => φ (L y)) ((fderiv ℝ φ (L x)).comp L) x :=
      hdiff.hasFDerivAt.comp x hL
    refine ext_inner_right (𝕜 := ℝ) fun v => ?_
    simp only [gradient]
    rw [hcomp.fderiv, toDual_symm_apply, ContinuousLinearMap.comp_apply]
    -- fderivφ (L v) = ⟪∇φ, L v⟫ = ⟪A.symm (∇φ), v⟫
    -- since ⟪A.symm w, v⟫ = ⟪w, (A.symm)† v⟫ = ⟪w, L v⟫
    set w : X := (toDual ℝ X).symm (fderiv ℝ φ (L x))
    change (fderiv ℝ φ (L x)) (L v) = ⟪(A.symm : X →L[ℝ] X) w, v⟫_ℝ
    have hinner : ⟪(A.symm : X →L[ℝ] X) w, v⟫_ℝ = ⟪w, L v⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right (A.symm : X →L[ℝ] X) w v).symm
    rw [hinner, toDual_symm_apply]
  · have hleft : ¬DifferentiableAt ℝ (fun y => φ (L y)) x := by
      intro h
      refine hdiff ?_
      have htinv : HasFDerivAt (fun y : X => Linv y) Linv (L x) := Linv.hasFDerivAt
      have hx : Linv (L x) = x := adjoint_comp_adjoint_symm A x
      have hg : HasFDerivAt (fun y => φ (L y)) (fderiv ℝ (fun y => φ (L y)) x)
          (Linv (L x)) := by
        rw [hx]; exact h.hasFDerivAt
      have hcomp : HasFDerivAt ((fun y => φ (L y)) ∘ fun y => Linv y)
          ((fderiv ℝ (fun y => φ (L y)) x).comp Linv) (L x) :=
        hg.comp (L x) htinv
      have heq : ((fun y => φ (L y)) ∘ fun y => Linv y) = φ := by
        funext y; simp [Function.comp_apply, L, Linv, adjoint_symm_comp_adjoint]
      rw [← heq]
      exact hcomp.differentiableAt
    simp only [gradient]
    rw [fderiv_zero_of_not_differentiableAt hleft, fderiv_zero_of_not_differentiableAt hdiff,
      map_zero, map_zero]

/-- The cotangent lift preserves Poisson brackets. -/
lemma preservesPoissonBracket_cotangentLift (A : X ≃L[ℝ] X) (p q : X) :
    PreservesPoissonBracket
      (fun p' q' => ((A.symm : X →L[ℝ] X).adjoint p', A q')) p q := by
  intro f g
  unfold poissonBracket
  have hqF : gradient (fun q' => f ((A.symm : X →L[ℝ] X).adjoint p) (A q')) q =
      (A : X →L[ℝ] X).adjoint
        (gradient (fun q' => f ((A.symm : X →L[ℝ] X).adjoint p) q') (A q)) :=
    gradient_comp_continuousLinearEquiv
      (fun q' => f ((A.symm : X →L[ℝ] X).adjoint p) q') A q
  have hqG : gradient (fun q' => g ((A.symm : X →L[ℝ] X).adjoint p) (A q')) q =
      (A : X →L[ℝ] X).adjoint
        (gradient (fun q' => g ((A.symm : X →L[ℝ] X).adjoint p) q') (A q)) :=
    gradient_comp_continuousLinearEquiv
      (fun q' => g ((A.symm : X →L[ℝ] X).adjoint p) q') A q
  have hpF : gradient (fun p' => f ((A.symm : X →L[ℝ] X).adjoint p') (A q)) p =
      A.symm (gradient (fun p' => f p' (A q))
        ((A.symm : X →L[ℝ] X).adjoint p)) :=
    gradient_comp_adjoint_symm (fun p' => f p' (A q)) A p
  have hpG : gradient (fun p' => g ((A.symm : X →L[ℝ] X).adjoint p') (A q)) p =
      A.symm (gradient (fun p' => g p' (A q))
        ((A.symm : X →L[ℝ] X).adjoint p)) :=
    gradient_comp_adjoint_symm (fun p' => g p' (A q)) A p
  simp only [hqF, hqG, hpF, hpG]
  have h1 : ⟪(A : X →L[ℝ] X).adjoint
        (gradient (fun q' => f ((A.symm : X →L[ℝ] X).adjoint p) q') (A q)),
      A.symm (gradient (fun p' => g p' (A q))
        ((A.symm : X →L[ℝ] X).adjoint p))⟫_ℝ =
      ⟪gradient (fun q' => f ((A.symm : X →L[ℝ] X).adjoint p) q') (A q),
        gradient (fun p' => g p' (A q))
          ((A.symm : X →L[ℝ] X).adjoint p)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [ContinuousLinearEquiv.apply_symm_apply]
  have h2 : ⟪A.symm (gradient (fun p' => f p' (A q))
        ((A.symm : X →L[ℝ] X).adjoint p)),
      (A : X →L[ℝ] X).adjoint
        (gradient (fun q' => g ((A.symm : X →L[ℝ] X).adjoint p) q') (A q))⟫_ℝ =
      ⟪gradient (fun p' => f p' (A q))
          ((A.symm : X →L[ℝ] X).adjoint p),
        gradient (fun q' => g ((A.symm : X →L[ℝ] X).adjoint p) q') (A q)⟫_ℝ := by
    -- ⟪A.symm u, A† v⟫ = ⟪A (A.symm u), v⟫ = ⟪u, v⟫
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [ContinuousLinearEquiv.apply_symm_apply]
  rw [h1, h2]

/-- Type-2 linear generator at an equivalence induces the cotangent lift:
`p = A† P`, `Q = A q`, hence `(P, Q) = ((A.symm)† p, A q)`. -/
lemma type2Linear_induces_cotangentLift (A : X ≃L[ℝ] X) (q P : X) :
    gradient (fun q' => type2LinearGenerating (A : X →L[ℝ] X) q' P) q =
        (A : X →L[ℝ] X).adjoint P ∧
      gradient (fun P' => type2LinearGenerating (A : X →L[ℝ] X) q P') P = A q ∧
      cotangentLiftCLM A ((A : X →L[ℝ] X).adjoint P, q) = (P, A q) := by
  refine ⟨?_, type2LinearGenerating_grad_P (A : X →L[ℝ] X) q P, ?_⟩
  · have h := type2LinearGenerating_grad_q (A : X →L[ℝ] X) q P
    refine h.trans ?_
    refine ext_inner_right (𝕜 := ℝ) fun v => ?_
    simp only [ContinuousLinearMap.adjoint_inner_left, toDual_symm_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  · simp only [cotangentLiftCLM_apply, Prod.mk.injEq, and_true]
    exact adjoint_symm_comp_adjoint A P

/-- For a linear isometry equivalence, `(A.symm)† = A`, so the cotangent lift is
simultaneous rotation. -/
lemma cotangentLiftCLM_linearIsometryEquiv (A : X ≃ₗᵢ[ℝ] X) :
    cotangentLiftCLM A.toContinuousLinearEquiv = simultaneousIsometryCLM A := by
  have hAdj : (A.toContinuousLinearEquiv.symm : X →L[ℝ] X).adjoint =
      (A.toContinuousLinearEquiv : X →L[ℝ] X) := by
    ext x
    refine ext_inner_right (𝕜 := ℝ) fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    -- ⟪x, A.symm y⟫ = ⟪A x, A (A.symm y)⟫ = ⟪A x, y⟫
    change ⟪x, (A.symm : X → X) y⟫_ℝ = ⟪(A : X → X) x, y⟫_ℝ
    rw [← A.inner_map_map x (A.symm y), A.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · simp [cotangentLiftCLM_apply, simultaneousIsometryCLM_apply, hAdj]
  · simp [cotangentLiftCLM_apply, simultaneousIsometryCLM_apply]

/-!

## K. Sp inverses for the linear generator family

-/

/-- If `L` is linear-symplectic and `L ∘ M = id`, then `M` is linear-symplectic.
(Right inverses of Sp maps are Sp.) -/
lemma isLinearSymplectic_of_right_inverse {L M : (X × X) →L[ℝ] (X × X)}
    (hL : IsLinearSymplectic L) (hLM : L.comp M = ContinuousLinearMap.id ℝ (X × X)) :
    IsLinearSymplectic M := by
  intro v w
  have h := hL (M v) (M w)
  -- h: ω(L(Mv), L(Mw)) = ω(Mv, Mw); rewrite L∘M = id on the left
  have hLv : L (M v) = v := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f : (X × X) →L[ℝ] (X × X) => f v) hLM
  have hLw : L (M w) = w := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f : (X × X) →L[ℝ] (X × X) => f w) hLM
  rw [hLv, hLw] at h
  exact h.symm

/-- Phase rotation squared is central inversion: `R²(p, q) = (−p, −q)`. -/
lemma phaseRotationCLM_comp_self (v : X × X) :
    phaseRotationCLM (phaseRotationCLM v) = -v := by
  ext <;> simp [phaseRotationCLM_apply, phaseRotation]

/-- Phase rotation has order 4: `R⁴ = id`. -/
lemma phaseRotationCLM_order_four (v : X × X) :
    phaseRotationCLM (phaseRotationCLM (phaseRotationCLM (phaseRotationCLM v))) = v := by
  rw [phaseRotationCLM_comp_self, phaseRotationCLM_comp_self, neg_neg]

/-- The inverse phase rotation `(p, q) ↦ (q, −p)` equals `R³`. -/
lemma phaseRotationCLM_inv_apply (v : X × X) :
    phaseRotationCLM (phaseRotationCLM (phaseRotationCLM v)) = (v.2, -v.1) := by
  simp [phaseRotationCLM_apply, phaseRotation]

/-- Scaling at `c` and scaling at `c⁻¹` are mutual inverses. -/
lemma scalingCLM_comp_inv (c : ℝ) (hc : c ≠ 0) (v : X × X) :
    scalingCLM c⁻¹ (inv_ne_zero hc) (scalingCLM c hc v) = v := by
  simp [scalingCLM_apply, smul_smul, hc]

lemma scalingCLM_inv_comp (c : ℝ) (hc : c ≠ 0) (v : X × X) :
    scalingCLM c hc (scalingCLM c⁻¹ (inv_ne_zero hc) v) = v := by
  simp [scalingCLM_apply, smul_smul, hc, inv_inv]
/-- Scaling at `c⁻¹` is linear-symplectic. -/
lemma isLinearSymplectic_scaling_inv (c : ℝ) (hc : c ≠ 0) :
    IsLinearSymplectic (X := X) (scalingCLM c⁻¹ (inv_ne_zero hc)) :=
  isLinearSymplectic_scaling c⁻¹ (inv_ne_zero hc)

/-- Cotangent lift of `A.symm` inverts the cotangent lift of `A`. -/
lemma cotangentLiftCLM_comp_symm (A : X ≃L[ℝ] X) (v : X × X) :
    cotangentLiftCLM A.symm (cotangentLiftCLM A v) = v := by
  -- A.symm lift: (p,q) ↦ (A† p, A.symm q); applied to ((A.symm)† p, A q)
  simp only [cotangentLiftCLM_apply, ContinuousLinearEquiv.symm_symm]
  apply Prod.ext
  · exact adjoint_comp_adjoint_symm A v.1
  · exact A.symm_apply_apply v.2

lemma cotangentLiftCLM_symm_comp (A : X ≃L[ℝ] X) (v : X × X) :
    cotangentLiftCLM A (cotangentLiftCLM A.symm v) = v := by
  simpa using cotangentLiftCLM_comp_symm A.symm v

/-- The inverse cotangent lift is linear-symplectic. -/
lemma isLinearSymplectic_cotangentLift_symm (A : X ≃L[ℝ] X) :
    IsLinearSymplectic (X := X) (cotangentLiftCLM A.symm) :=
  isLinearSymplectic_cotangentLift A.symm

/-!

## L. Linear Sp generators as continuous linear equivalences

-/

/-- Inverse phase rotation `(p, q) ↦ (q, −p)` as a continuous linear map (`R³`). -/
noncomputable def phaseRotationInvCLM : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ X X)
    (-ContinuousLinearMap.fst ℝ X X)

@[simp] lemma phaseRotationInvCLM_apply (v : X × X) :
    phaseRotationInvCLM v = (v.2, -v.1) :=
  rfl

lemma phaseRotationInvCLM_eq_R3 (v : X × X) :
    phaseRotationInvCLM v = phaseRotationCLM (phaseRotationCLM (phaseRotationCLM v)) := by
  simp [phaseRotationCLM_apply, phaseRotationInvCLM_apply, phaseRotation]

lemma phaseRotationCLM_leftInverse :
    Function.LeftInverse (phaseRotationInvCLM (X := X)) phaseRotationCLM := by
  intro v
  simp [phaseRotationCLM_apply, phaseRotationInvCLM_apply, phaseRotation]

lemma phaseRotationCLM_rightInverse :
    Function.RightInverse (phaseRotationInvCLM (X := X)) phaseRotationCLM := by
  intro v
  simp [phaseRotationCLM_apply, phaseRotationInvCLM_apply, phaseRotation]

/-- Phase rotation as a continuous linear equivalence (`R⁴ = id`). -/
noncomputable def phaseRotationCLE : (X × X) ≃L[ℝ] (X × X) :=
  ContinuousLinearEquiv.equivOfInverse
    phaseRotationCLM phaseRotationInvCLM
    phaseRotationCLM_leftInverse phaseRotationCLM_rightInverse

@[simp] lemma phaseRotationCLE_apply (v : X × X) :
    (phaseRotationCLE (X := X)) v = phaseRotation v :=
  rfl

@[simp] lemma phaseRotationCLE_symm_apply (v : X × X) :
    (phaseRotationCLE (X := X)).symm v = (v.2, -v.1) :=
  rfl

lemma isLinearSymplectic_phaseRotationCLE :
    IsLinearSymplectic (X := X) (phaseRotationCLE (X := X)).toContinuousLinearMap :=
  isLinearSymplectic_phaseRotation

lemma isLinearSymplectic_phaseRotationCLE_symm :
    IsLinearSymplectic (X := X) (phaseRotationCLE (X := X)).symm.toContinuousLinearMap := by
  -- Direct: ω((q,−p),(q',−p')) = ⟨q,−p'⟩ − ⟨q',−p⟩ = ⟨p,q'⟩ − ⟨p',q⟩ = ω((p,q),(p',q'))
  intro v w
  change canonicalSymplectic (phaseRotationInvCLM v) (phaseRotationInvCLM w) =
    canonicalSymplectic v w
  simp only [phaseRotationInvCLM_apply, canonicalSymplectic, inner_neg_right]
  rw [real_inner_comm v.2 w.1, real_inner_comm w.2 v.1]
  ring

/-- Scaling `(p, q) ↦ (c • p, c⁻¹ • q)` as a continuous linear equivalence (`c ≠ 0`). -/
noncomputable def scalingCLE (c : ℝ) (hc : c ≠ 0) : (X × X) ≃L[ℝ] (X × X) :=
  ContinuousLinearEquiv.equivOfInverse
    (scalingCLM c hc) (scalingCLM c⁻¹ (inv_ne_zero hc))
    (fun v => scalingCLM_comp_inv c hc v) (fun v => scalingCLM_inv_comp c hc v)

@[simp] lemma scalingCLE_apply (c : ℝ) (hc : c ≠ 0) (v : X × X) :
    scalingCLE c hc v = (c • v.1, c⁻¹ • v.2) :=
  rfl

lemma isLinearSymplectic_scalingCLE (c : ℝ) (hc : c ≠ 0) :
    IsLinearSymplectic (X := X) (scalingCLE c hc).toContinuousLinearMap :=
  isLinearSymplectic_scaling c hc

lemma isLinearSymplectic_scalingCLE_symm (c : ℝ) (hc : c ≠ 0) :
    IsLinearSymplectic (X := X) (scalingCLE c hc).symm.toContinuousLinearMap :=
  isLinearSymplectic_scaling_inv c hc

/-- Linear shear `(p, q) ↦ (p − B q, q)` as a continuous linear equivalence. -/
noncomputable def linearShearCLE (B : X →L[ℝ] X) : (X × X) ≃L[ℝ] (X × X) :=
  ContinuousLinearEquiv.equivOfInverse
    (linearShearCLM B) (linearShearCLM (-B))
    (fun v => linearShearCLM_comp_neg B v) (fun v => linearShearCLM_neg_comp B v)

@[simp] lemma linearShearCLE_apply (B : X →L[ℝ] X) (v : X × X) :
    linearShearCLE B v = (v.1 - B v.2, v.2) := by
  simp [linearShearCLE, ContinuousLinearEquiv.equivOfInverse_apply, linearShearCLM_apply]

lemma isLinearSymplectic_linearShearCLE (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) :
    IsLinearSymplectic (X := X) (linearShearCLE B).toContinuousLinearMap :=
  isLinearSymplectic_linearShear B hB

lemma isLinearSymplectic_linearShearCLE_symm (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) :
    IsLinearSymplectic (X := X) (linearShearCLE B).symm.toContinuousLinearMap :=
  isLinearSymplectic_linearShear_neg B hB

/-- Cotangent lift of `A` as a continuous linear equivalence. -/
noncomputable def cotangentLiftCLE (A : X ≃L[ℝ] X) : (X × X) ≃L[ℝ] (X × X) :=
  ContinuousLinearEquiv.equivOfInverse
    (cotangentLiftCLM A) (cotangentLiftCLM A.symm)
    (fun v => cotangentLiftCLM_comp_symm A v) (fun v => cotangentLiftCLM_symm_comp A v)

@[simp] lemma cotangentLiftCLE_apply (A : X ≃L[ℝ] X) (v : X × X) :
    cotangentLiftCLE A v = ((A.symm : X →L[ℝ] X).adjoint v.1, A v.2) :=
  rfl

lemma isLinearSymplectic_cotangentLiftCLE (A : X ≃L[ℝ] X) :
    IsLinearSymplectic (X := X) (cotangentLiftCLE A).toContinuousLinearMap :=
  isLinearSymplectic_cotangentLift A

lemma isLinearSymplectic_cotangentLiftCLE_symm (A : X ≃L[ℝ] X) :
    IsLinearSymplectic (X := X) (cotangentLiftCLE A).symm.toContinuousLinearMap :=
  isLinearSymplectic_cotangentLift_symm A

/-- Composition of Sp continuous linear equivalences remains Sp on the underlying map. -/
lemma isLinearSymplectic_CLE_comp (e₁ e₂ : (X × X) ≃L[ℝ] (X × X))
    (h₁ : IsLinearSymplectic e₁.toContinuousLinearMap)
    (h₂ : IsLinearSymplectic e₂.toContinuousLinearMap) :
    IsLinearSymplectic (e₁.trans e₂).toContinuousLinearMap := by
  change IsLinearSymplectic (e₂.toContinuousLinearMap.comp e₁.toContinuousLinearMap)
  exact isLinearSymplectic_comp h₂ h₁

/-!

## M. Sp CLE Poisson pullback via phase gradient / HVF

The phase-space gradient packages the two partial Riesz gradients. The Hamiltonian vector
field is the 90° phase rotation of that pair: `X_H = J ∇H` with `J = phaseRotation`. For an
Sp continuous linear equivalence `L`, jointly Fréchet-differentiable observables satisfy
`ω(X_H, z) = −dH(z)` and therefore `X_{H∘L} = L⁻¹ ∘ X_H ∘ L`, which pulls Poisson brackets
back. Specialising to `linearShearCLE` recovers the DifferentiableAt shear CT of §I by the
abstract Sp path.

-/

/-- Phase-space gradient: the pair `(∇_p H, ∇_q H)` of partial Riesz gradients. -/
def phaseGradient (H : X → X → ℝ) (p q : X) : X × X :=
  (gradient (fun p' => H p' q) p, gradient (fun q' => H p q') q)

/-- `X_H = phaseRotation (phaseGradient H)`: the HVF is the 90° rotation of the phase gradient. -/
lemma hamiltonianVectorField_eq_phaseRotation_phaseGradient (H : X → X → ℝ) (p q : X) :
    hamiltonianVectorField H p q = phaseRotation (phaseGradient H p q) :=
  rfl

/-- Under joint Fréchet differentiability, `ω(X_H, z) = −(fderiv (uncurry H) z)`. -/
lemma canonicalSymplectic_hamiltonianVectorField_eq_neg_fderiv
    (H : X → X → ℝ) (p q : X)
    (hH : DifferentiableAt ℝ (Function.uncurry H) (p, q)) (z : X × X) :
    canonicalSymplectic (hamiltonianVectorField H p q) z =
      -(fderiv ℝ (Function.uncurry H) (p, q) z) := by
  have hfd := fderiv_uncurry H (p, q) z hH
  unfold hamiltonianVectorField canonicalSymplectic
  simp only [inner_neg_left]
  -- Goal: -⟪∇q, z.2⟫ - ⟪z.1, ∇p⟫ = -(⟪∇p, z.1⟫ + ⟪∇q, z.2⟫)
  have hrewrite :
      fderiv ℝ (Function.uncurry H) (p, q) z =
        ⟪gradient (fun p' => H p' q) p, z.1⟫_ℝ +
          ⟪gradient (fun q' => H p q') q, z.2⟫_ℝ := by
    -- `fderiv_uncurry` is stated with `↿H`; align with `Function.uncurry`.
    change (fderiv ℝ (↿H) (p, q)) z =
        ⟪gradient (fun p' => H p' q) p, z.1⟫_ℝ +
          ⟪gradient (fun q' => H p q') q, z.2⟫_ℝ
    rw [hfd]
    simp only [gradient, toDual_symm_apply]
  rw [hrewrite, real_inner_comm z.1]
  ring

/-- Symm of an Sp CLE is Sp (right inverse of Sp is Sp). -/
lemma isLinearSymplectic_CLE_symm (L : (X × X) ≃L[ℝ] (X × X))
    (hL : IsLinearSymplectic L.toContinuousLinearMap) :
    IsLinearSymplectic L.symm.toContinuousLinearMap :=
  isLinearSymplectic_of_right_inverse hL <| by
    apply ContinuousLinearMap.ext
    intro v
    exact L.apply_symm_apply v

/-- For Sp `L`, `ω(Lv, w) = ω(v, L.symm w)`. -/
lemma canonicalSymplectic_CLE_apply_left (L : (X × X) ≃L[ℝ] (X × X))
    (hL : IsLinearSymplectic L.toContinuousLinearMap) (v w : X × X) :
    canonicalSymplectic (L v) w = canonicalSymplectic v (L.symm w) := by
  have hSp := hL v (L.symm w)
  -- ω(Lv, L(L.symm w)) = ω(v, L.symm w)
  simpa [ContinuousLinearEquiv.apply_symm_apply] using hSp

/-- Pullback of the Hamiltonian vector field under an Sp CLE, at a joint-Fréchet point:
`X_{H∘L}(x) = L.symm (X_H (L x))`. -/
lemma hamiltonianVectorField_comp_isLinearSymplectic_CLE
    (L : (X × X) ≃L[ℝ] (X × X))
    (hL : IsLinearSymplectic L.toContinuousLinearMap)
    (H : X → X → ℝ) (p q : X)
    (hH : DifferentiableAt ℝ (Function.uncurry H) (L (p, q))) :
    hamiltonianVectorField (fun p' q' => H (L (p', q')).1 (L (p', q')).2) p q =
      L.symm (hamiltonianVectorField H (L (p, q)).1 (L (p, q)).2) := by
  set Hpull : X → X → ℝ := fun p' q' => H (L (p', q')).1 (L (p', q')).2
  have huncurry : Function.uncurry Hpull = Function.uncurry H ∘ (fun z : X × X => L z) := by
    funext z; rfl
  have hHpull : DifferentiableAt ℝ (Function.uncurry Hpull) (p, q) := by
    rw [huncurry]
    exact DifferentiableAt.comp (x := (p, q)) hH
      (L : (X × X) →L[ℝ] (X × X)).differentiableAt
  -- Show L (X_Hpull) = X_H ∘ L by ω-nondegeneracy, using ω(X_H, z) = −dH(z).
  have hL_apply :
      L (hamiltonianVectorField Hpull p q) =
        hamiltonianVectorField H (L (p, q)).1 (L (p, q)).2 := by
    refine eq_of_sub_eq_zero (canonicalSymplectic_nondegenerate _ fun v => ?_)
    have hleft := canonicalSymplectic_CLE_apply_left L hL
      (hamiltonianVectorField Hpull p q) v
    have hpull :=
      canonicalSymplectic_hamiltonianVectorField_eq_neg_fderiv Hpull p q hHpull (L.symm v)
    have horig :=
      canonicalSymplectic_hamiltonianVectorField_eq_neg_fderiv H
        (L (p, q)).1 (L (p, q)).2 hH v
    have hchain :
        fderiv ℝ (Function.uncurry Hpull) (p, q) (L.symm v) =
          fderiv ℝ (Function.uncurry H) (L (p, q)) v := by
      have hcomp :
          HasFDerivAt (Function.uncurry H ∘ fun z : X × X => (L : X × X → X × X) z)
            ((fderiv ℝ (Function.uncurry H) (L (p, q))).comp
              (L : (X × X) →L[ℝ] (X × X))) (p, q) :=
        hH.hasFDerivAt.comp (p, q) L.hasFDerivAt
      have heq : Function.uncurry Hpull =
          Function.uncurry H ∘ fun z : X × X => (L : X × X → X × X) z := huncurry
      rw [heq, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      simp [L.apply_symm_apply]
    have hEq :
        canonicalSymplectic (L (hamiltonianVectorField Hpull p q)) v =
          canonicalSymplectic
            (hamiltonianVectorField H (L (p, q)).1 (L (p, q)).2) v := by
      calc
        canonicalSymplectic (L (hamiltonianVectorField Hpull p q)) v
            = canonicalSymplectic (hamiltonianVectorField Hpull p q) (L.symm v) := hleft
        _ = -(fderiv ℝ (Function.uncurry Hpull) (p, q) (L.symm v)) := hpull
        _ = -(fderiv ℝ (Function.uncurry H) (L (p, q)) v) := by rw [hchain]
        _ = canonicalSymplectic
              (hamiltonianVectorField H (L (p, q)).1 (L (p, q)).2) v := horig.symm
    -- ω(u − w, v) = ω(u, v) − ω(w, v)
    simp only [sub_eq_add_neg]
    rw [canonicalSymplectic_add_left, ← neg_one_smul (R := ℝ),
      canonicalSymplectic_smul_left, hEq]
    ring
  -- Apply L.symm to both sides.
  have h := congrArg (fun w : X × X => L.symm w) hL_apply
  simpa [ContinuousLinearEquiv.symm_apply_apply] using h

/-- Sp continuous linear equivalences pull Poisson brackets back at jointly Fréchet points. -/
lemma poissonBracket_pullback_isLinearSymplectic_CLE
    (L : (X × X) ≃L[ℝ] (X × X))
    (hL : IsLinearSymplectic L.toContinuousLinearMap)
    (p q : X) (f g : X → X → ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (L (p, q)))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (L (p, q))) :
    poissonBracket (fun p' q' => f (L (p', q')).1 (L (p', q')).2)
      (fun p' q' => g (L (p', q')).1 (L (p', q')).2) p q =
      poissonBracket f g (L (p, q)).1 (L (p, q)).2 := by
  have hsymm := isLinearSymplectic_CLE_symm L hL
  rw [poissonBracket_eq_neg_canonicalSymplectic,
    poissonBracket_eq_neg_canonicalSymplectic]
  have hfL := hamiltonianVectorField_comp_isLinearSymplectic_CLE L hL f p q hf
  have hgL := hamiltonianVectorField_comp_isLinearSymplectic_CLE L hL g p q hg
  simp only [hfL, hgL]
  -- −ω(L.symm X_f, L.symm X_g) = −ω(X_f, X_g) since L.symm is Sp
  exact congrArg Neg.neg
    (hsymm (hamiltonianVectorField f (L (p, q)).1 (L (p, q)).2)
      (hamiltonianVectorField g (L (p, q)).1 (L (p, q)).2))

/-- Shear Poisson pullback via the abstract Sp CLE path (`linearShearCLE`). -/
lemma poissonBracket_pullback_linearShear_of_CLE (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (p q : X)
    (f g : X → X → ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p - B q, q))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (p - B q, q)) :
    poissonBracket (fun p' q' => f (p' - B q') q') (fun p' q' => g (p' - B q') q') p q =
      poissonBracket f g (p - B q) q := by
  have hL : IsLinearSymplectic (linearShearCLE (X := X) B).toContinuousLinearMap :=
    isLinearSymplectic_linearShearCLE B hB
  have himg : (linearShearCLE (X := X) B) (p, q) = (p - B q, q) := by
    simp [linearShearCLE_apply]
  -- Rewrite DifferentiableAt hypotheses at L(p,q)
  have hf' : DifferentiableAt ℝ (Function.uncurry f)
      ((linearShearCLE (X := X) B) (p, q)) := by simpa [himg] using hf
  have hg' : DifferentiableAt ℝ (Function.uncurry g)
      ((linearShearCLE (X := X) B) (p, q)) := by simpa [himg] using hg
  have h := poissonBracket_pullback_isLinearSymplectic_CLE
    (linearShearCLE (X := X) B) hL p q f g hf' hg'
  -- Simplify L(p',q') = (p'-B q', q') on both sides
  simpa [linearShearCLE_apply, himg] using h

/-!

## N. General type-2 generating functions (Liouville exactness)

A type-2 generating function is an arbitrary scalar `S(q, P)`. The fibre map
`(q, P) ↦ (p, Q) := (∇_q S, ∇_P S)` recovers the classical type-2 relations. On the
`(q, P)` chart the Liouville pairing `⟪p, δq⟫ − ⟪P, δQ⟫` equals `d(S − ⟪P, Q⟫)` when
`S` is `ContDiff ℝ 2` — exactness of this 1-form is the generating-function criterion
for canonicity. Identity / linear / shear generators of §§E–H are special fibres.

-/

/-- Old momentum from a type-2 generator: `p = ∇_q S(·, P)`. -/
def type2P (S : X → X → ℝ) (z : X × X) : X :=
  gradient (fun q' => S q' z.2) z.1

/-- New position from a type-2 generator: `Q = ∇_P S(q, ·)`. -/
def type2Q (S : X → X → ℝ) (z : X × X) : X :=
  gradient (fun P' => S z.1 P') z.2

/-- Type-2 fibre map `(q, P) ↦ (p, Q) = (∇_q S, ∇_P S)`. -/
def type2FibreMap (S : X → X → ℝ) (z : X × X) : X × X :=
  (type2P S z, type2Q S z)

@[simp] lemma type2FibreMap_apply (S : X → X → ℝ) (z : X × X) :
    type2FibreMap S z = (type2P S z, type2Q S z) :=
  rfl

/-- Type-2 gauge `S − ⟪P, Q⟫` on the `(q, P)` chart. -/
def type2Gauge (S : X → X → ℝ) (z : X × X) : ℝ :=
  Function.uncurry S z - ⟪z.2, type2Q S z⟫_ℝ

/-- Under joint Fréchet differentiability, `type2P` is the Riesz dual of
`fderiv(uncurry S) ∘ inl`. -/
lemma type2P_eq_toDual_fderiv (S : X → X → ℝ) (z : X × X)
    (hS : DifferentiableAt ℝ (Function.uncurry S) z) :
    type2P S z =
      (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry S) z).comp (ContinuousLinearMap.inl ℝ X X)) := by
  refine ext_inner_right (𝕜 := ℝ) fun v => ?_
  have hfd := fderiv_curry_fst (Function.uncurry S) z.1 z.2 hS v
  -- fderiv (curry) = fderiv(uncurry) (v, 0)
  simp only [type2P, gradient, toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  -- align curry with partial
  have hcurry : (fun q' => Function.curry (Function.uncurry S) q' z.2) =
      fun q' => S q' z.2 := by
    funext q'; rfl
  rw [← hcurry, hfd]

/-- Under joint Fréchet differentiability, `type2Q` is the Riesz dual of
`fderiv(uncurry S) ∘ inr`. -/
lemma type2Q_eq_toDual_fderiv (S : X → X → ℝ) (z : X × X)
    (hS : DifferentiableAt ℝ (Function.uncurry S) z) :
    type2Q S z =
      (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry S) z).comp (ContinuousLinearMap.inr ℝ X X)) := by
  refine ext_inner_right (𝕜 := ℝ) fun v => ?_
  have hfd := fderiv_curry_snd (Function.uncurry S) z.1 z.2 hS v
  simp only [type2Q, gradient, toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  have hcurry : Function.curry (Function.uncurry S) z.1 = fun P' => S z.1 P' := by
    funext P'; rfl
  rw [← hcurry, hfd]

/-- ContDiff-2 of `uncurry S` makes the fibre component `type2Q` differentiable. -/
lemma differentiable_type2Q (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) :
    Differentiable ℝ (type2Q S) := by
  -- ContDiff 2 ⇒ ContDiff 1 of the Fréchet derivative map
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry S)) :=
    ContDiff.fderiv_right (m := 1) hS (by norm_num)
  -- type2Q = toDual.symm ∘ (fderiv(uncurry S) · ∘ inr)
  have hform : type2Q S =
      fun w => (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inr ℝ X X)) := by
    funext w
    exact type2Q_eq_toDual_fderiv S w (hS.differentiable (by norm_num)).differentiableAt
  rw [hform]
  -- ContDiff 1 of (· ∘ inr), then apply continuous-linear toDual.symm
  have hcomp : ContDiff ℝ 1
      (fun w => (fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inr ℝ X X)) :=
    hfderiv.clm_comp contDiff_const
  exact ContDiff.differentiable
    ((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp hcomp)
    one_ne_zero

/-- ContDiff-2 of `uncurry S` makes the fibre component `type2P` differentiable. -/
lemma differentiable_type2P (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) :
    Differentiable ℝ (type2P S) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry S)) :=
    ContDiff.fderiv_right (m := 1) hS (by norm_num)
  have hform : type2P S =
      fun w => (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inl ℝ X X)) := by
    funext w
    exact type2P_eq_toDual_fderiv S w (hS.differentiable (by norm_num)).differentiableAt
  rw [hform]
  have hcomp : ContDiff ℝ 1
      (fun w => (fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inl ℝ X X)) :=
    hfderiv.clm_comp contDiff_const
  exact ContDiff.differentiable
    ((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp hcomp)
    one_ne_zero

/-- Identity fibre: `S = ⟪P, q⟫` gives `(p, Q) = (P, q)`. -/
lemma type2FibreMap_identity (z : X × X) :
    type2FibreMap (fun q P => ⟪P, q⟫_ℝ) z = (z.2, z.1) := by
  refine Prod.ext ?_ ?_
  · simpa [type2FibreMap, type2P] using (hasGradientAt_inner_left z.2 z.1).gradient
  · simpa [type2FibreMap, type2Q] using (hasGradientAt_inner_right z.1 z.2).gradient

/-- Linear fibre: `S = ⟪P, A q⟫` gives `(p, Q) = (A† P, A q)` as Riesz dual of `P ∘ A`. -/
lemma type2FibreMap_linear (A : X →L[ℝ] X) (z : X × X) :
    type2P (type2LinearGenerating A) z =
        (InnerProductSpace.toDual ℝ X).symm
          ((InnerProductSpace.toDual ℝ X z.2).comp A) ∧
      type2Q (type2LinearGenerating A) z = A z.1 := by
  refine ⟨?_, ?_⟩
  · simpa [type2P] using type2LinearGenerating_grad_q A z.1 z.2
  · simpa [type2Q] using type2LinearGenerating_grad_P A z.1 z.2

/-- Shear fibre: `S = ⟪P, q⟫ + W(q)` gives `(p, Q) = (P + ∇W, q)` when `W` is differentiable. -/
lemma type2FibreMap_shear (W : X → ℝ) (z : X × X) (hW : DifferentiableAt ℝ W z.1) :
    type2P (type2ShearGenerating W) z = z.2 + gradient W z.1 ∧
      type2Q (type2ShearGenerating W) z = z.1 := by
  refine ⟨?_, ?_⟩
  · simpa [type2P] using type2ShearGenerating_grad_q W z.1 z.2 hW
  · simpa [type2Q] using type2ShearGenerating_grad_P W z.1 z.2

/-- ContDiff-2 Liouville exactness for type-2 generators:
`⟪p, δq⟫ − ⟪P, δQ⟫ = d(S − ⟪P, Q⟫)` on the `(q, P)` chart. -/
lemma type2_liouville_exact (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (z δz : X × X) :
    ⟪type2P S z, δz.1⟫_ℝ -
        ⟪z.2, fderiv ℝ (type2Q S) z δz⟫_ℝ =
      fderiv ℝ (type2Gauge S) z δz := by
  have hS1 : Differentiable ℝ (Function.uncurry S) :=
    hS.differentiable (by norm_num)
  have hSat : DifferentiableAt ℝ (Function.uncurry S) z := hS1.differentiableAt
  have hQ : DifferentiableAt ℝ (type2Q S) z := (differentiable_type2Q S hS) z
  -- dS(δz) = ⟪p, δq⟫ + ⟪Q, δP⟫
  have hdS :
      fderiv ℝ (Function.uncurry S) z δz =
        ⟪type2P S z, δz.1⟫_ℝ + ⟪type2Q S z, δz.2⟫_ℝ := by
    have hfd := fderiv_uncurry S z δz hSat
    -- align ↿ with Function.uncurry and rewrite via gradients
    change (fderiv ℝ (↿S) z) δz =
        ⟪type2P S z, δz.1⟫_ℝ + ⟪type2Q S z, δz.2⟫_ℝ
    rw [hfd]
    simp only [type2P, type2Q, gradient, toDual_symm_apply]
  -- d⟨P, Q⟩(δz) = ⟪δP, Q⟫ + ⟪P, DQ δz⟫
  have hSnd : HasFDerivAt (fun w : X × X => w.2) (ContinuousLinearMap.snd ℝ X X) z :=
    (ContinuousLinearMap.snd ℝ X X).hasFDerivAt
  have hQf : HasFDerivAt (type2Q S) (fderiv ℝ (type2Q S) z) z := hQ.hasFDerivAt
  have hpair : HasFDerivAt (fun w : X × X => ⟪w.2, type2Q S w⟫_ℝ)
      ((fderivInnerCLM ℝ (z.2, type2Q S z)).comp
        ((ContinuousLinearMap.snd ℝ X X).prod (fderiv ℝ (type2Q S) z))) z :=
    hSnd.inner (𝕜 := ℝ) hQf
  have hdPQ :
      fderiv ℝ (fun w : X × X => ⟪w.2, type2Q S w⟫_ℝ) z δz =
        ⟪δz.2, type2Q S z⟫_ℝ + ⟪z.2, fderiv ℝ (type2Q S) z δz⟫_ℝ := by
    rw [hpair.fderiv]
    simp [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    abel
  -- gauge = S − ⟨P,Q⟩, so d(gauge) = dS − d⟨P,Q⟩
  have hGform : type2Gauge S =
      Function.uncurry S - fun w => ⟪w.2, type2Q S w⟫_ℝ := rfl
  have hGdiff : DifferentiableAt ℝ (type2Gauge S) z := by
    rw [hGform]
    exact hSat.sub hpair.differentiableAt
  have hdG :
      fderiv ℝ (type2Gauge S) z δz =
        fderiv ℝ (Function.uncurry S) z δz -
          fderiv ℝ (fun w : X × X => ⟪w.2, type2Q S w⟫_ℝ) z δz := by
    rw [hGform, fderiv_sub hSat hpair.differentiableAt]
    simp only [sub_apply]
  -- assemble
  rw [hdG, hdS, hdPQ, real_inner_comm δz.2]
  ring

/-!

## O. Type-2 fibre IFT (local C¹ diffeomorphism)

ContDiff-2 of `S` makes the fibre map ContDiff-1. When its Fréchet derivative at a point
is a continuous linear equivalence, the inverse-function theorem supplies a local C¹
diffeomorphism — the local type-2 ⇒ CT bridge (Arnold Ch. 9), paired with
`type2_liouville_exact`.

-/

/-- ContDiff-2 of `uncurry S` makes `type2Q` ContDiff-1. -/
lemma contDiff_type2Q (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) :
    ContDiff ℝ 1 (type2Q S) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry S)) :=
    ContDiff.fderiv_right (m := 1) hS (by norm_num)
  have hform : type2Q S =
      fun w => (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inr ℝ X X)) := by
    funext w
    exact type2Q_eq_toDual_fderiv S w (hS.differentiable (by norm_num)).differentiableAt
  rw [hform]
  have hcomp : ContDiff ℝ 1
      (fun w => (fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inr ℝ X X)) :=
    hfderiv.clm_comp contDiff_const
  exact (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp hcomp

/-- ContDiff-2 of `uncurry S` makes `type2P` ContDiff-1. -/
lemma contDiff_type2P (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) :
    ContDiff ℝ 1 (type2P S) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry S)) :=
    ContDiff.fderiv_right (m := 1) hS (by norm_num)
  have hform : type2P S =
      fun w => (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inl ℝ X X)) := by
    funext w
    exact type2P_eq_toDual_fderiv S w (hS.differentiable (by norm_num)).differentiableAt
  rw [hform]
  have hcomp : ContDiff ℝ 1
      (fun w => (fderiv ℝ (Function.uncurry S) w).comp (ContinuousLinearMap.inl ℝ X X)) :=
    hfderiv.clm_comp contDiff_const
  exact (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp hcomp

/-- ContDiff-2 of `uncurry S` makes the fibre map ContDiff-1. -/
lemma contDiff_type2FibreMap (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) :
    ContDiff ℝ 1 (type2FibreMap S) := by
  have hP := contDiff_type2P S hS
  have hQ := contDiff_type2Q S hS
  have hform : type2FibreMap S = fun w => (type2P S w, type2Q S w) := by
    funext w; rfl
  rw [hform]
  exact hP.prodMk hQ

/-- Inverse-function theorem for a ContDiff-2 type-2 fibre with invertible derivative:
local C¹ diffeomorphism of the `(q,P)` chart. -/
noncomputable def type2FibreLocalHomeomorph (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (z₀ : X × X)
    (e : (X × X) ≃L[ℝ] (X × X))
    (he : HasFDerivAt (type2FibreMap S) (e : (X × X) →L[ℝ] (X × X)) z₀) :
    OpenPartialHomeomorph (X × X) (X × X) :=
  ((contDiff_type2FibreMap S hS).contDiffAt (x := z₀)).toOpenPartialHomeomorph
    (type2FibreMap S) he one_ne_zero

lemma type2FibreLocalHomeomorph_coe (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (z₀ : X × X)
    (e : (X × X) ≃L[ℝ] (X × X))
    (he : HasFDerivAt (type2FibreMap S) (e : (X × X) →L[ℝ] (X × X)) z₀) :
    (type2FibreLocalHomeomorph S hS z₀ e he : (X × X) → (X × X)) = type2FibreMap S :=
  rfl

lemma mem_type2FibreLocalHomeomorph_source (S : X → X → ℝ)
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (z₀ : X × X)
    (e : (X × X) ≃L[ℝ] (X × X))
    (he : HasFDerivAt (type2FibreMap S) (e : (X × X) →L[ℝ] (X × X)) z₀) :
    z₀ ∈ (type2FibreLocalHomeomorph S hS z₀ e he).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ he one_ne_zero

/-- Identity fibre is globally `Prod.swap`, hence a CLE (invertible everywhere). -/
lemma type2FibreMap_identity_eq_prodComm :
    type2FibreMap (fun q P : X => ⟪P, q⟫_ℝ) =
      ⇑(ContinuousLinearEquiv.prodComm ℝ X X) := by
  funext z
  exact type2FibreMap_identity z

lemma hasFDerivAt_type2FibreMap_identity (z₀ : X × X) :
    HasFDerivAt (type2FibreMap (fun q P : X => ⟪P, q⟫_ℝ))
      (ContinuousLinearEquiv.prodComm ℝ X X : (X × X) →L[ℝ] (X × X)) z₀ := by
  rw [type2FibreMap_identity_eq_prodComm]
  exact (ContinuousLinearEquiv.prodComm ℝ X X).hasFDerivAt

/-- ContDiff of the identity type-2 generator `S(q,P)=⟪P,q⟫`. -/
lemma contDiff_type2IdentityGenerating :
    ContDiff ℝ 2 (Function.uncurry fun q P : X => ⟪P, q⟫_ℝ) := by
  change ContDiff ℝ 2 (fun z : X × X => ⟪z.2, z.1⟫_ℝ)
  -- ⟪z.2, z.1⟫ = contDiff_inner ∘ (snd, fst)
  exact contDiff_inner.comp (contDiff_snd.prodMk contDiff_fst)

/-- Identity type-2 fibre as a local homeomorphism via IFT data (globally `Prod.swap`). -/
noncomputable def type2IdentityFibreLocalHomeomorph (z₀ : X × X) :
    OpenPartialHomeomorph (X × X) (X × X) :=
  type2FibreLocalHomeomorph (fun q P => ⟪P, q⟫_ℝ) contDiff_type2IdentityGenerating z₀
    (ContinuousLinearEquiv.prodComm ℝ X X) (hasFDerivAt_type2FibreMap_identity z₀)

/-- Linear map `(q,P) ↦ (P + B q, q)` on the type-2 fibre chart. -/
noncomputable def type2LinearShearFibreCLM (B : X →L[ℝ] X) : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ X X + B.comp (ContinuousLinearMap.fst ℝ X X))
    (ContinuousLinearMap.fst ℝ X X)

@[simp] lemma type2LinearShearFibreCLM_apply (B : X →L[ℝ] X) (z : X × X) :
    type2LinearShearFibreCLM B z = (z.2 + B z.1, z.1) :=
  rfl

/-- Inverse fibre map `(p,q) ↦ (q, p - B q)`. -/
noncomputable def type2LinearShearFibreCLM_inv (B : X →L[ℝ] X) : (X × X) →L[ℝ] (X × X) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ X X)
    (ContinuousLinearMap.fst ℝ X X - B.comp (ContinuousLinearMap.snd ℝ X X))

@[simp] lemma type2LinearShearFibreCLM_inv_apply (B : X →L[ℝ] X) (z : X × X) :
    type2LinearShearFibreCLM_inv B z = (z.2, z.1 - B z.2) :=
  rfl

lemma type2LinearShearFibreCLM_left_inv (B : X →L[ℝ] X) (z : X × X) :
    type2LinearShearFibreCLM_inv B (type2LinearShearFibreCLM B z) = z := by
  simp [sub_eq_add_neg, add_assoc, add_zero]

lemma type2LinearShearFibreCLM_right_inv (B : X →L[ℝ] X) (z : X × X) :
    type2LinearShearFibreCLM B (type2LinearShearFibreCLM_inv B z) = z := by
  simp [sub_eq_add_neg, add_assoc, add_zero]

/-- Linear shear fibre `(q,P) ↦ (P + B q, q)` as a continuous linear equivalence. -/
noncomputable def type2LinearShearFibreCLE (B : X →L[ℝ] X) :
    (X × X) ≃L[ℝ] (X × X) :=
  ContinuousLinearEquiv.equivOfInverse
    (type2LinearShearFibreCLM B) (type2LinearShearFibreCLM_inv B)
    (type2LinearShearFibreCLM_left_inv B) (type2LinearShearFibreCLM_right_inv B)

@[simp] lemma type2LinearShearFibreCLE_apply (B : X →L[ℝ] X) (z : X × X) :
    type2LinearShearFibreCLE B z = (z.2 + B z.1, z.1) := by
  simp [type2LinearShearFibreCLE, ContinuousLinearEquiv.equivOfInverse_apply]

/-- Differentiability of the quadratic potential (from its known Fréchet derivative). -/
lemma differentiableAt_type2QuadraticPotential (B : X →L[ℝ] X) (q : X) :
    DifferentiableAt ℝ (type2QuadraticPotential B) q := by
  have hfull : HasFDerivAt (fun y : X => ⟪B y, y⟫_ℝ)
      ((fderivInnerCLM ℝ (B q, q)).comp (B.prod (ContinuousLinearMap.id ℝ X))) q :=
    B.hasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id q)
  have hhalf : HasFDerivAt (type2QuadraticPotential B)
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (B q, q)).comp
        (B.prod (ContinuousLinearMap.id ℝ X))) q := by
    convert hfull.const_smul (1 / 2 : ℝ) using 1
    funext y; rfl
  exact hhalf.differentiableAt

/-- Quadratic type-2 shear fibre equals the linear CLE `(q,P) ↦ (P+Bq, q)`. -/
lemma type2FibreMap_quadratic_eq_CLE (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (z : X × X) :
    type2FibreMap (type2ShearGenerating (type2QuadraticPotential B)) z =
      type2LinearShearFibreCLE B z := by
  have hshear := type2FibreMap_shear (type2QuadraticPotential B) z
    (differentiableAt_type2QuadraticPotential B z.1)
  refine Prod.ext ?_ ?_
  · have hgrad := type2QuadraticPotential_grad B hB z.1
    simpa [type2LinearShearFibreCLE, hgrad] using hshear.1
  · simpa [type2LinearShearFibreCLE] using hshear.2

lemma hasFDerivAt_type2FibreMap_quadratic (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (z₀ : X × X) :
    HasFDerivAt (type2FibreMap (type2ShearGenerating (type2QuadraticPotential B)))
      (type2LinearShearFibreCLE B : (X × X) →L[ℝ] (X × X)) z₀ := by
  have hfun :
      type2FibreMap (type2ShearGenerating (type2QuadraticPotential B)) =
        ⇑(type2LinearShearFibreCLE B) := by
    funext z; exact type2FibreMap_quadratic_eq_CLE B hB z
  rw [hfun]
  exact (type2LinearShearFibreCLE B).hasFDerivAt

/-!

## P. Linear symplectic group of continuous linear equivalences

Sp maps that admit continuous linear inverses form a group under composition — the
coordinate model of the linear symplectic group on `X × X`.

-/

/-- An Sp continuous linear equivalence: underlying CLM pulls `ω` back to itself. -/
def IsLinearSymplecticCLE (e : (X × X) ≃L[ℝ] (X × X)) : Prop :=
  IsLinearSymplectic e.toContinuousLinearMap

lemma isLinearSymplecticCLE_refl :
    IsLinearSymplecticCLE (ContinuousLinearEquiv.refl ℝ (X × X)) :=
  isLinearSymplectic_id

lemma isLinearSymplecticCLE_trans {e₁ e₂ : (X × X) ≃L[ℝ] (X × X)}
    (h₁ : IsLinearSymplecticCLE e₁) (h₂ : IsLinearSymplecticCLE e₂) :
    IsLinearSymplecticCLE (e₁.trans e₂) :=
  isLinearSymplectic_CLE_comp e₁ e₂ h₁ h₂

lemma isLinearSymplecticCLE_symm {e : (X × X) ≃L[ℝ] (X × X)}
    (h : IsLinearSymplecticCLE e) :
    IsLinearSymplecticCLE e.symm :=
  isLinearSymplectic_CLE_symm e h

/-- The linear symplectic group as a subtype of continuous linear equivalences.
Group laws are `isLinearSymplecticCLE_refl` / `_trans` / `_symm` (id, composition, inverse). -/
def LinearSymplecticCLE :=
  { e : (X × X) ≃L[ℝ] (X × X) // IsLinearSymplecticCLE e }

lemma phaseRotationCLE_mem_linearSymplecticCLE :
    IsLinearSymplecticCLE (phaseRotationCLE (X := X)) :=
  isLinearSymplectic_phaseRotationCLE

lemma scalingCLE_mem_linearSymplecticCLE (c : ℝ) (hc : c ≠ 0) :
    IsLinearSymplecticCLE (scalingCLE (X := X) c hc) :=
  isLinearSymplectic_scalingCLE c hc

lemma linearShearCLE_mem_linearSymplecticCLE (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) :
    IsLinearSymplecticCLE (linearShearCLE (X := X) B) :=
  isLinearSymplectic_linearShearCLE B hB

lemma cotangentLiftCLE_mem_linearSymplecticCLE (A : X ≃L[ℝ] X) :
    IsLinearSymplecticCLE (cotangentLiftCLE (X := X) A) :=
  isLinearSymplectic_cotangentLiftCLE A

/-!

## Q. Shear Poisson pullback sealed at DifferentiableAt

The sharp gate for the linear shear is joint Fréchet differentiability of each observable
at the image point. ContDiff-1 is the smooth special case. The unguarded
`PreservesPoissonBracket` (∀ observables, no gate) is not the correct statement for the
shear: separate partials do not imply joint Fréchet, so the coupled q-chain rule fails in
general.

-/

/-- Sealed DifferentiableAt form of shear Poisson pullback, packaged like
`PreservesPoissonBracket` but quantified over jointly Fréchet-differentiable observables. -/
lemma preservesPoissonBracket_linearShear_differentiableAt (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (p q : X)
    (f g : X → X → ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p - B q, q))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (p - B q, q)) :
    poissonBracket (fun p' q' => f (p' - B q') q') (fun p' q' => g (p' - B q') q') p q =
      poissonBracket f g (p - B q) q :=
  poissonBracket_pullback_linearShear B hB p q f g hf hg

/-- ContDiff-1 observables: smooth special case of the sealed shear gate. -/
lemma preservesPoissonBracket_linearShear_contDiff (B : X →L[ℝ] X)
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (p q : X)
    (f g : X → X → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    poissonBracket (fun p' q' => f (p' - B q') q') (fun p' q' => g (p' - B q') q') p q =
      poissonBracket f g (p - B q) q :=
  poissonBracket_pullback_linearShear_contDiff B hB p q f g hf hg

end ClassicalMechanics
