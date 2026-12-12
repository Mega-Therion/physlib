/-
Copyright (c) 2026 Rithwik Ranganathan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rithwik Ranganathan
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.HamiltonsEquations
public import Physlib.Mathematics.Calculus.Gradient
public import Physlib.Mathematics.Calculus.Hessian
public import Physlib.Mathematics.KroneckerDelta.Basic
/-!

# The Poisson bracket

The Poisson bracket of phase-space observables and their Hamiltonian time evolution.

## i. Overview

The Poisson bracket packages, into a single antisymmetric bilinear operation on phase-space
functions, the way an observable evolves along a Hamiltonian flow. Following the convention of
`hamiltonEqOp` in `HamiltonsEquations.lean`, a phase-space function is a function `f : X → X → ℝ`
read as `f p q` for `p` a momentum and `q` a position, both valued in a real inner product space
`X`. The bracket of two such functions is

$$\{f, g\} := \left\langle \frac{\partial f}{\partial q}, \frac{\partial g}{\partial p}
  \right\rangle - \left\langle \frac{\partial f}{\partial p}, \frac{\partial g}{\partial q}
  \right\rangle,$$

built from the same currying-and-`gradient` idiom `hamiltonEqOp` already uses to express partial
derivatives on phase space.

## ii. Key results

- `poissonBracket` : the Poisson bracket of two phase-space functions.
- `poissonBracket_eq_of_hasGradientAt` : computes the bracket from known partial gradients.
- `poissonBracket_antisymm` : the bracket is antisymmetric.
- `poissonBracket_self` : every observable Poisson-commutes with itself.
- `poissonBracket_position_momentum`, `poissonBracket_position_position`,
  `poissonBracket_momentum_momentum` : the canonical bracket relations for Euclidean coordinates.
- `poissonBracket_add_left`, `poissonBracket_add_right`, `poissonBracket_const_mul_left`,
  `poissonBracket_const_mul_right` : the bracket is bilinear, that is additive and homogeneous in
  each argument.
- `poissonBracket_const_left`, `poissonBracket_const_right` : the bracket with a constant
  observable vanishes in either argument.
- `poissonBracket_mul_left`, `poissonBracket_mul_right` : the bracket satisfies the Leibniz rule
  in each argument.
- `poissonBracket_jacobi_affineObservable` : the Jacobi identity for affine observables.
- `poissonBracket_jacobi` : the Jacobi identity for `C²` observables (zero `sorry`).
- `inner_positionGradient_gradient_momentum_poissonBracket` /
  `inner_momentumGradient_gradient_position_poissonBracket` : Hessian contractions of one
  nested bracket (Stage 2 transport into Poisson form).
- `deriv_comp_eq_inner_gradient_add` : the time derivative of a phase-space function composed with
  a trajectory is the sum of its gradients paired with the trajectory's velocities.
- `deriv_comp_eq_poissonBracket` : along a solution of Hamilton's equations, the time derivative of
  an observable is its Poisson bracket with the Hamiltonian.
- `hasDerivAt_comp_eq_poissonBracket` gives the same identity at a single real time.
- `observable_eq_of_poissonBracket_eq_zero` gives conservation on a time interval.
- `hamiltonian_eq_of_hamiltonEq` : energy conservation for a time-independent Hamiltonian
  (`{H,H}=0` along Hamilton flow).

## iii. Table of contents

- A. The definition of the Poisson bracket
- B. Antisymmetry
- C. Bilinearity
- D. The Leibniz rule
- E. Time evolution along a Hamiltonian flow
  - E.1. The chain rule for a phase-space function along a trajectory
  - E.2. Time evolution as the Poisson bracket with the Hamiltonian
- F. Canonical coordinate relations
- G. Affine observables
- H. Hessian expansion of nested brackets

## iv. References

* G. J. Sussman and J. Wisdom, "Structure and Interpretation of Classical Mechanics", Section 3.2.
  <https://groups.csail.mit.edu/mac/users/gjs/6946/sicm-html/book-Z-H-37.html>.
  [ref: sussman_wisdom_sicm]
-/

@[expose] public section

open InnerProductSpace KroneckerDelta Time

namespace ClassicalMechanics

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

-- Jacobi identity: see `poissonBracket_jacobi` in section H (requires ContDiff 2).

/-!

## A. The definition of the Poisson bracket

-/

/-- The Poisson bracket of two phase-space functions `f g : X → X → ℝ`, each read as `f p q` for
a momentum `p` and a position `q`, at a point `(p, q)` of phase space. -/
noncomputable def poissonBracket (f g : X → X → ℝ) (p q : X) : ℝ :=
  ⟪gradient (fun q' => f p q') q, gradient (fun p' => g p' q) p⟫_ℝ -
  ⟪gradient (fun p' => f p' q) p, gradient (fun q' => g p q') q⟫_ℝ

/-- The Poisson bracket of two phase-space functions whose partial gradients at `(p, q)` are
known. -/
lemma poissonBracket_eq_of_hasGradientAt {f g : X → X → ℝ} {p q fp fq gp gq : X}
    (hfp : HasGradientAt (fun p' => f p' q) fp p) (hfq : HasGradientAt (fun q' => f p q') fq q)
    (hgp : HasGradientAt (fun p' => g p' q) gp p) (hgq : HasGradientAt (fun q' => g p q') gq q) :
    poissonBracket f g p q = ⟪fq, gp⟫_ℝ - ⟪fp, gq⟫_ℝ := by
  rw [poissonBracket, hfq.gradient, hgp.gradient, hfp.gradient, hgq.gradient]

/-!

## B. Antisymmetry

-/

/-- The Poisson bracket is antisymmetric. -/
lemma poissonBracket_antisymm (f g : X → X → ℝ) (p q : X) :
    poissonBracket f g p q = -poissonBracket g f p q := by
  simp only [poissonBracket, neg_sub]
  rw [real_inner_comm (gradient (fun p' => g p' q) p) (gradient (fun q' => f p q') q),
    real_inner_comm (gradient (fun q' => g p q') q) (gradient (fun p' => f p' q) p)]

/-- The Poisson bracket of a phase-space function with itself vanishes. -/
lemma poissonBracket_self (f : X → X → ℝ) (p q : X) : poissonBracket f f p q = 0 := by
  have h := poissonBracket_antisymm f f p q
  linarith

/-!

## C. Bilinearity

The bracket is additive and homogeneous under scaling by a constant in each argument. We prove
this for the first argument; the second-argument versions follow from `poissonBracket_antisymm`.

-/

/-- The Poisson bracket is additive in its first argument, for functions differentiable in both
phase-space directions. -/
lemma poissonBracket_add_left (f₁ f₂ g : X → X → ℝ) (p q : X)
    (hf₁p : DifferentiableAt ℝ (fun p' => f₁ p' q) p)
    (hf₂p : DifferentiableAt ℝ (fun p' => f₂ p' q) p)
    (hf₁q : DifferentiableAt ℝ (fun q' => f₁ p q') q)
    (hf₂q : DifferentiableAt ℝ (fun q' => f₂ p q') q) :
    poissonBracket (fun p' q' => f₁ p' q' + f₂ p' q') g p q =
      poissonBracket f₁ g p q + poissonBracket f₂ g p q := by
  simp only [poissonBracket]
  rw [gradient_add hf₁q hf₂q, gradient_add hf₁p hf₂p, inner_add_left, inner_add_left]
  ring

/-- The Poisson bracket is homogeneous of degree one in its first argument, for a function
differentiable in both phase-space directions. -/
lemma poissonBracket_const_mul_left (c : ℝ) (f g : X → X → ℝ) (p q : X)
    (hfp : DifferentiableAt ℝ (fun p' => f p' q) p)
    (hfq : DifferentiableAt ℝ (fun q' => f p q') q) :
    poissonBracket (fun p' q' => c * f p' q') g p q = c * poissonBracket f g p q := by
  simp only [poissonBracket]
  rw [gradient_const_mul c hfq, gradient_const_mul c hfp, inner_smul_left, inner_smul_left]
  simp [mul_sub]

/-- The Poisson bracket is additive in its second argument. -/
lemma poissonBracket_add_right (f g₁ g₂ : X → X → ℝ) (p q : X)
    (hg₁p : DifferentiableAt ℝ (fun p' => g₁ p' q) p)
    (hg₂p : DifferentiableAt ℝ (fun p' => g₂ p' q) p)
    (hg₁q : DifferentiableAt ℝ (fun q' => g₁ p q') q)
    (hg₂q : DifferentiableAt ℝ (fun q' => g₂ p q') q) :
    poissonBracket f (fun p' q' => g₁ p' q' + g₂ p' q') p q =
      poissonBracket f g₁ p q + poissonBracket f g₂ p q := by
  rw [poissonBracket_antisymm f, poissonBracket_add_left g₁ g₂ f p q hg₁p hg₂p hg₁q hg₂q,
    poissonBracket_antisymm g₁ f, poissonBracket_antisymm g₂ f]
  ring

/-- The Poisson bracket is homogeneous of degree one in its second argument. -/
lemma poissonBracket_const_mul_right (c : ℝ) (f g : X → X → ℝ) (p q : X)
    (hgp : DifferentiableAt ℝ (fun p' => g p' q) p)
    (hgq : DifferentiableAt ℝ (fun q' => g p q') q) :
    poissonBracket f (fun p' q' => c * g p' q') p q = c * poissonBracket f g p q := by
  rw [poissonBracket_antisymm f, poissonBracket_const_mul_left c g f p q hgp hgq,
    poissonBracket_antisymm g f]
  ring

/-- The Poisson bracket of a constant observable in the first argument vanishes. -/
@[simp]
lemma poissonBracket_const_left (c : ℝ) (g : X → X → ℝ) (p q : X) :
    poissonBracket (fun _ _ => c) g p q = 0 := by
  simp [poissonBracket]

/-- The Poisson bracket of a constant observable in the second argument vanishes. -/
@[simp]
lemma poissonBracket_const_right (c : ℝ) (f : X → X → ℝ) (p q : X) :
    poissonBracket f (fun _ _ => c) p q = 0 := by
  simp [poissonBracket]

/-!

## D. The Leibniz rule

-/

/-- The Poisson bracket satisfies the Leibniz rule in its first argument. -/
lemma poissonBracket_mul_left (f₁ f₂ g : X → X → ℝ) (p q : X)
    (hf₁p : DifferentiableAt ℝ (fun p' => f₁ p' q) p)
    (hf₂p : DifferentiableAt ℝ (fun p' => f₂ p' q) p)
    (hf₁q : DifferentiableAt ℝ (fun q' => f₁ p q') q)
    (hf₂q : DifferentiableAt ℝ (fun q' => f₂ p q') q) :
    poissonBracket (fun p' q' => f₁ p' q' * f₂ p' q') g p q =
      poissonBracket f₁ g p q * f₂ p q + f₁ p q * poissonBracket f₂ g p q := by
  simp only [poissonBracket]
  rw [(hf₁q.hasGradientAt.mul hf₂q.hasGradientAt).gradient,
    (hf₁p.hasGradientAt.mul hf₂p.hasGradientAt).gradient]
  simp only [inner_add_left, real_inner_smul_left]
  ring

/-- The Poisson bracket satisfies the Leibniz rule in its second argument. -/
lemma poissonBracket_mul_right (f g₁ g₂ : X → X → ℝ) (p q : X)
    (hg₁p : DifferentiableAt ℝ (fun p' => g₁ p' q) p)
    (hg₂p : DifferentiableAt ℝ (fun p' => g₂ p' q) p)
    (hg₁q : DifferentiableAt ℝ (fun q' => g₁ p q') q)
    (hg₂q : DifferentiableAt ℝ (fun q' => g₂ p q') q) :
    poissonBracket f (fun p' q' => g₁ p' q' * g₂ p' q') p q =
      poissonBracket f g₁ p q * g₂ p q + g₁ p q * poissonBracket f g₂ p q := by
  rw [poissonBracket_antisymm f, poissonBracket_mul_left g₁ g₂ f p q hg₁p hg₂p hg₁q hg₂q,
    poissonBracket_antisymm g₁ f, poissonBracket_antisymm g₂ f]
  ring

/-!

## E. Time evolution along a Hamiltonian flow

-/

/-!

### E.1. The chain rule for a phase-space function along a trajectory

-/

/-- The time derivative of a phase-space function `f` composed with trajectories `p q : Time → X`
is the sum of the gradients of `f` paired with the velocities `∂ₜ p` and `∂ₜ q`. -/
lemma deriv_comp_eq_inner_gradient_add (f : X → X → ℝ) (p q : Time → X) (t : Time)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p t, q t)) :
    ∂ₜ (fun t => f (p t) (q t)) t =
      ⟪gradient (fun p' => f p' (q t)) (p t), ∂ₜ p t⟫_ℝ +
      ⟪gradient (fun q' => f (p t) q') (q t), ∂ₜ q t⟫_ℝ := by
  have hF : HasFDerivAt (fun t => f (p t) (q t))
      ((fderiv ℝ (Function.uncurry f) (p t, q t)).comp ((fderiv ℝ p t).prod (fderiv ℝ q t))) t :=
    HasFDerivAt.comp (f := fun t => (p t, q t)) t hf.hasFDerivAt
      (hp.hasFDerivAt.prodMk hq.hasFDerivAt)
  rw [Time.deriv_eq, hF.fderiv]
  have hchain := fderiv_uncurry f (p t, q t) (∂ₜ p t, ∂ₜ q t) hf
  change (fderiv ℝ (Function.uncurry f) (p t, q t)) _ = _ at hchain
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ← Time.deriv_eq, inner_gradient_left] using hchain

/-!

### E.2. Time evolution as the Poisson bracket with the Hamiltonian

-/

/-- Along a solution of Hamilton's equations for a Hamiltonian `H`, the time derivative of a
phase-space observable `f` is its Poisson bracket with `H t`. -/
theorem deriv_comp_eq_poissonBracket (H : Time → X → X → ℝ) (p q : Time → X) (f : X → X → ℝ)
    (t : Time) (heq : hamiltonEqOp H p q = 0)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p t, q t)) :
    ∂ₜ (fun t => f (p t) (q t)) t = poissonBracket f (H t) (p t) (q t) := by
  obtain ⟨hq', hp'⟩ := (hamiltonEqOp_eq_zero_iff_hamiltons_equations H p q).mp heq
  rw [deriv_comp_eq_inner_gradient_add f p q t hp hq hf, hq' t, hp' t, inner_neg_right]
  unfold poissonBracket
  ring

/-- The Poisson bracket gives the derivative of an observable at a real time where the
position and momentum derivatives satisfy Hamilton's equations. -/
lemma hasDerivAt_comp_eq_poissonBracket (H f : X → X → ℝ) {p q : ℝ → X} {t : ℝ}
    (hp : HasDerivAt p (-gradient (fun p' => H (p t) p') (q t)) t)
    (hq : HasDerivAt q (gradient (fun q' => H q' (q t)) (p t)) t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p t, q t)) :
    HasDerivAt (fun s => f (p s) (q s)) (poissonBracket f H (p t) (q t)) t := by
  have hpq : HasDerivAt (fun s => (p s, q s))
      (-gradient (fun q' => H (p t) q') (q t), gradient (fun p' => H p' (q t)) (p t)) t :=
    by simpa [ContinuousLinearMap.prod_apply] using
      (hp.hasFDerivAt.prodMk hq.hasFDerivAt).hasDerivAt
  have hd := hf.hasFDerivAt.comp_hasDerivAt t hpq
  have hbr := fderiv_uncurry f (p t, q t)
    (-gradient (fun q' => H (p t) q') (q t), gradient (fun p' => H p' (q t)) (p t)) hf
  change (fderiv ℝ (Function.uncurry f) (p t, q t)) _ = _ at hbr
  rw [hbr, ← inner_gradient_left, ← inner_gradient_left, inner_neg_right,
    neg_add_eq_sub, ← poissonBracket] at hd
  exact hd

/-- A time-independent observable takes the same value at any two times in an interval
where the trajectory satisfies Hamilton's equations and the observable Poisson-commutes
with the possibly time-dependent Hamiltonian along the trajectory. -/
lemma observable_eq_of_poissonBracket_eq_zero (H : ℝ → X → X → ℝ) {p q : ℝ → X}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hp : ∀ t ∈ s, HasDerivAt p (-gradient (fun q' => H t (p t) q') (q t)) t)
    (hq : ∀ t ∈ s, HasDerivAt q (gradient (fun p' => H t p' (q t)) (p t)) t)
    (f : X → X → ℝ) (hf : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry f) (p t, q t))
    (hbr : ∀ t ∈ s, poissonBracket f (H t) (p t) (q t) = 0)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) : f (p t₁) (q t₁) = f (p t₂) (q t₂) := by
  have hd t (ht : t ∈ s) : HasDerivAt (fun u => f (p u) (q u)) 0 t := by
    simpa only [hbr t ht] using
      hasDerivAt_comp_eq_poissonBracket (H t) f (hp t ht) (hq t ht) (hf t ht)
  have bound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun _ _ => (norm_zero (E := ℝ)).le) h₂ h₁
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using bound

/-- Energy conservation for a time-independent Hamiltonian: along a Hamilton trajectory on a
convex time interval, `H(p(t), q(t))` is constant. This is `{H,H} = 0` plus
`observable_eq_of_poissonBracket_eq_zero`. -/
lemma hamiltonian_eq_of_hamiltonEq (H : X → X → ℝ) {p q : ℝ → X}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hp : ∀ t ∈ s, HasDerivAt p (-gradient (fun q' => H (p t) q') (q t)) t)
    (hq : ∀ t ∈ s, HasDerivAt q (gradient (fun p' => H p' (q t)) (p t)) t)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry H) (p t, q t))
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    H (p t₁) (q t₁) = H (p t₂) (q t₂) :=
  observable_eq_of_poissonBracket_eq_zero (fun _ => H) hs hp hq H hH
    (fun t _ => poissonBracket_self H (p t) (q t)) h₁ h₂

/-!

## F. Canonical coordinate relations

For Euclidean phase space, position and momentum coordinates satisfy
`{qᵢ, pⱼ} = δᵢⱼ`, while brackets between two position coordinates or two momentum coordinates
vanish.
The argument order remains momentum first, position second, as in `poissonBracket`.

-/

/-- The Poisson bracket of a position coordinate with a momentum coordinate is the Kronecker
delta. -/
@[simp]
lemma poissonBracket_position_momentum {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (fun _ q => q i) (fun p _ => p j) p q = δ[i,j] := by
  simp [poissonBracket, gradient_coord, gradient_fun_const, EuclideanSpace.inner_single_left,
    PiLp.single_apply, kroneckerDelta, eq_comm]

/-- The Poisson bracket of two position coordinates vanishes. -/
@[simp]
lemma poissonBracket_position_position {ι : Type*} [Fintype ι] (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (fun _ q => q i) (fun _ q => q j) p q = 0 := by
  simp [poissonBracket, gradient_fun_const]

/-- The Poisson bracket of two momentum coordinates vanishes. -/
@[simp]
lemma poissonBracket_momentum_momentum {ι : Type*} [Fintype ι] (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (fun p _ => p i) (fun p _ => p j) p q = 0 := by
  simp [poissonBracket, gradient_fun_const]

/-!

## G. Affine observables

An affine observable is linear in momentum and position up to an additive constant. Its partial
gradients are constant, so brackets of affine observables are constant and all doubly nested
brackets between them vanish. In particular, the Jacobi identity holds for affine observables
without any second-order calculus.

-/

/-- An affine phase-space observable, represented by its constant momentum and position
gradients and its additive constant. -/
structure AffineObservable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  /-- The constant momentum gradient of an affine observable. -/
  momentumGradient : X
  /-- The constant position gradient of an affine observable. -/
  positionGradient : X
  /-- The additive constant of an affine observable. -/
  constant : ℝ

namespace AffineObservable

/-- The phase-space function represented by an affine observable. -/
noncomputable def toFun (f : AffineObservable X) : X → X → ℝ :=
  fun p q => (⟪f.momentumGradient, p⟫_ℝ + ⟪f.positionGradient, q⟫_ℝ) + f.constant

/-- The momentum gradient of an affine observable is its momentum-gradient coefficient. -/
lemma hasGradientAt_momentum (f : AffineObservable X) (p q : X) :
    HasGradientAt (fun p' => f.toFun p' q) f.momentumGradient p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (((toDual ℝ X f.momentumGradient).hasFDerivAt.add_const
    ⟪f.positionGradient, q⟫_ℝ).add_const f.constant)

/-- The position gradient of an affine observable is its position-gradient coefficient. -/
lemma hasGradientAt_position (f : AffineObservable X) (p q : X) :
    HasGradientAt (fun q' => f.toFun p q') f.positionGradient q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (((toDual ℝ X f.positionGradient).hasFDerivAt.const_add
    ⟪f.momentumGradient, p⟫_ℝ).add_const f.constant)

/-- The constant value of the Poisson bracket of two affine observables. -/
noncomputable def bracketConst (f g : AffineObservable X) : ℝ :=
  ⟪f.positionGradient, g.momentumGradient⟫_ℝ -
    ⟪f.momentumGradient, g.positionGradient⟫_ℝ

/-- The Poisson bracket of two affine observables is the constant pairing of their momentum and
position gradients. -/
lemma poissonBracket_affineObservable (f g : AffineObservable X) (p q : X) :
    poissonBracket f.toFun g.toFun p q = f.bracketConst g := by
  exact poissonBracket_eq_of_hasGradientAt
    (f.hasGradientAt_momentum p q) (f.hasGradientAt_position p q)
    (g.hasGradientAt_momentum p q) (g.hasGradientAt_position p q)

end AffineObservable

/-- The Jacobi identity for affine observables. Since brackets of affine observables are
constant, every doubly nested bracket in the cyclic sum vanishes. -/
lemma poissonBracket_jacobi_affineObservable (f g h : AffineObservable X) (p q : X) :
    poissonBracket f.toFun (fun p' q' => poissonBracket g.toFun h.toFun p' q') p q +
      poissonBracket g.toFun (fun p' q' => poissonBracket h.toFun f.toFun p' q') p q +
      poissonBracket h.toFun (fun p' q' => poissonBracket f.toFun g.toFun p' q') p q = 0 := by
  have hgh : (fun p' q' => poissonBracket g.toFun h.toFun p' q') =
      fun _ _ => g.bracketConst h := by
    funext p' q'
    exact AffineObservable.poissonBracket_affineObservable g h p' q'
  have hhf : (fun p' q' => poissonBracket h.toFun f.toFun p' q') =
      fun _ _ => h.bracketConst f := by
    funext p' q'
    exact AffineObservable.poissonBracket_affineObservable h f p' q'
  have hfg : (fun p' q' => poissonBracket f.toFun g.toFun p' q') =
      fun _ _ => f.bracketConst g := by
    funext p' q'
    exact AffineObservable.poissonBracket_affineObservable f g p' q'
  rw [hgh, poissonBracket_const_right (g.bracketConst h) f.toFun p q,
    hhf, poissonBracket_const_right (h.bracketConst f) g.toFun p q,
    hfg, poissonBracket_const_right (f.bracketConst g) h.toFun p q]
  ring

/-!

## H. Hessian expansion of nested brackets

Under a `C²` hypothesis on the uncurried observables, one nested Poisson bracket expands into
four product-Hessian contractions. These are the Stage-2 transport lemmas specialized to the
outer pairing that appears in `{f,{g,h}}`.

-/

/-- Momentum partial gradient of a curried phase-space observable. -/
noncomputable def momentumGradientAt (f : X → X → ℝ) (p q : X) : X :=
  gradient (fun p' => f p' q) p

/-- Position partial gradient of a curried phase-space observable. -/
noncomputable def positionGradientAt (f : X → X → ℝ) (p q : X) : X :=
  gradient (fun q' => f p q') q

/-- Differentiability of `p ↦ {g,h}(p,q)` from `C²` hypotheses on `g` and `h`. -/
lemma differentiableAt_poissonBracket_momentum
    (g h : X → X → ℝ) (p q : X)
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    DifferentiableAt ℝ (fun p' => poissonBracket g h p' q) p := by
  unfold poissonBracket
  have hgq := differentiableAt_positionGradient_wrt_momentum g p q hg
  have hhp := differentiableAt_momentumGradient_wrt_momentum h p q hh
  have hgp := differentiableAt_momentumGradient_wrt_momentum g p q hg
  have hhq := differentiableAt_positionGradient_wrt_momentum h p q hh
  exact ((hgq.inner (𝕜 := ℝ) hhp).sub (hgp.inner (𝕜 := ℝ) hhq))

/-- Differentiability of `q ↦ {g,h}(p,q)` from `C²` hypotheses on `g` and `h`. -/
lemma differentiableAt_poissonBracket_position
    (g h : X → X → ℝ) (p q : X)
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    DifferentiableAt ℝ (fun q' => poissonBracket g h p q') q := by
  unfold poissonBracket
  have hgq := differentiableAt_positionGradient_wrt_position g p q hg
  have hhp := differentiableAt_momentumGradient_wrt_position h p q hh
  have hgp := differentiableAt_momentumGradient_wrt_position g p q hg
  have hhq := differentiableAt_positionGradient_wrt_position h p q hh
  exact ((hgq.inner (𝕜 := ℝ) hhp).sub (hgp.inner (𝕜 := ℝ) hhq))

/-- Outer momentum contraction of `{g,h}` against the position gradient of `f`. -/
lemma inner_positionGradient_gradient_momentum_poissonBracket
    (f g h : X → X → ℝ) (p q : X)
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    ⟪positionGradientAt f p q, gradient (fun p' => poissonBracket g h p' q) p⟫_ℝ =
      secondFDerivProd (Function.uncurry g) (p, q)
        (positionGradientAt f p q, 0) (0, momentumGradientAt h p q) +
      secondFDerivProd (Function.uncurry h) (p, q)
        (positionGradientAt f p q, 0) (positionGradientAt g p q, 0) -
      secondFDerivProd (Function.uncurry g) (p, q)
        (positionGradientAt f p q, 0) (positionGradientAt h p q, 0) -
      secondFDerivProd (Function.uncurry h) (p, q)
        (positionGradientAt f p q, 0) (0, momentumGradientAt g p q) := by
  set u : X := positionGradientAt f p q
  have hpair :
      ⟪u, gradient (fun p' => poissonBracket g h p' q) p⟫_ℝ =
        fderiv ℝ (fun p' => poissonBracket g h p' q) p u := by
    exact (inner_gradient_right (f := fun p' => poissonBracket g h p' q) (x := u) (y := p))
  rw [hpair]
  have hgq := differentiableAt_positionGradient_wrt_momentum g p q hg
  have hhp := differentiableAt_momentumGradient_wrt_momentum h p q hh
  have hgp := differentiableAt_momentumGradient_wrt_momentum g p q hg
  have hhq := differentiableAt_positionGradient_wrt_momentum h p q hh
  have h1 :
      fderiv ℝ (fun p' =>
          ⟪gradient (fun q' => g p' q') q, gradient (fun p'' => h p'' q) p'⟫_ℝ) p u =
        ⟪gradient (fun q' => g p q') q, fderiv ℝ (fun p' => gradient (fun p'' => h p'' q) p') p u⟫_ℝ +
        ⟪fderiv ℝ (fun p' => gradient (fun q' => g p' q') q) p u, gradient (fun p'' => h p'' q) p⟫_ℝ :=
    fderiv_inner_apply (𝕜 := ℝ) hgq hhp u
  have h2 :
      fderiv ℝ (fun p' =>
          ⟪gradient (fun p'' => g p'' q) p', gradient (fun q' => h p' q') q⟫_ℝ) p u =
        ⟪gradient (fun p'' => g p'' q) p, fderiv ℝ (fun p' => gradient (fun q' => h p' q') q) p u⟫_ℝ +
        ⟪fderiv ℝ (fun p' => gradient (fun p'' => g p'' q) p') p u, gradient (fun q' => h p q') q⟫_ℝ :=
    fderiv_inner_apply (𝕜 := ℝ) hgp hhq u
  have t1' :
      ⟪gradient (fun q' => g p q') q,
          fderiv ℝ (fun p' => gradient (fun p'' => h p'' q) p') p u⟫_ℝ =
        secondFDerivProd (Function.uncurry h) (p, q) (u, 0)
          (positionGradientAt g p q, 0) := by
    rw [real_inner_comm]
    simpa [positionGradientAt] using
      (inner_fderiv_momentumGradient_wrt_momentum h p q u (positionGradientAt g p q) hh)
  have t2' :
      ⟪fderiv ℝ (fun p' => gradient (fun q' => g p' q') q) p u,
          gradient (fun p'' => h p'' q) p⟫_ℝ =
        secondFDerivProd (Function.uncurry g) (p, q) (u, 0)
          (0, momentumGradientAt h p q) := by
    simpa [momentumGradientAt] using
      (inner_fderiv_positionGradient_wrt_momentum g p q u (momentumGradientAt h p q) hg)
  have t3' :
      ⟪gradient (fun p'' => g p'' q) p,
          fderiv ℝ (fun p' => gradient (fun q' => h p' q') q) p u⟫_ℝ =
        secondFDerivProd (Function.uncurry h) (p, q) (u, 0)
          (0, momentumGradientAt g p q) := by
    rw [real_inner_comm]
    simpa [momentumGradientAt] using
      (inner_fderiv_positionGradient_wrt_momentum h p q u (momentumGradientAt g p q) hh)
  have t4' :
      ⟪fderiv ℝ (fun p' => gradient (fun p'' => g p'' q) p') p u,
          gradient (fun q' => h p q') q⟫_ℝ =
        secondFDerivProd (Function.uncurry g) (p, q) (u, 0)
          (positionGradientAt h p q, 0) := by
    simpa [positionGradientAt] using
      (inner_fderiv_momentumGradient_wrt_momentum g p q u (positionGradientAt h p q) hg)
  have hBapply : fderiv ℝ (fun p' => poissonBracket g h p' q) p u =
      fderiv ℝ (fun p' =>
          ⟪gradient (fun q' => g p' q') q, gradient (fun p'' => h p'' q) p'⟫_ℝ) p u -
        fderiv ℝ (fun p' =>
          ⟪gradient (fun p'' => g p'' q) p', gradient (fun q' => h p' q') q⟫_ℝ) p u := by
    simp only [poissonBracket]
    change (fderiv ℝ
        ((fun p' => ⟪gradient (fun q' => g p' q') q, gradient (fun p'' => h p'' q) p'⟫_ℝ) -
          (fun p' => ⟪gradient (fun p'' => g p'' q) p', gradient (fun q' => h p' q') q⟫_ℝ)) p) u =
      _
    rw [fderiv_sub (hgq.inner (𝕜 := ℝ) hhp) (hgp.inner (𝕜 := ℝ) hhq)]
    rfl
  rw [hBapply, h1, h2, t1', t2', t3', t4']
  abel

/-- Outer position contraction of `{g,h}` against the momentum gradient of `f`. -/
lemma inner_momentumGradient_gradient_position_poissonBracket
    (f g h : X → X → ℝ) (p q : X)
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    ⟪momentumGradientAt f p q, gradient (fun q' => poissonBracket g h p q') q⟫_ℝ =
      secondFDerivProd (Function.uncurry g) (p, q)
        (0, momentumGradientAt f p q) (0, momentumGradientAt h p q) +
      secondFDerivProd (Function.uncurry h) (p, q)
        (0, momentumGradientAt f p q) (positionGradientAt g p q, 0) -
      secondFDerivProd (Function.uncurry g) (p, q)
        (0, momentumGradientAt f p q) (positionGradientAt h p q, 0) -
      secondFDerivProd (Function.uncurry h) (p, q)
        (0, momentumGradientAt f p q) (0, momentumGradientAt g p q) := by
  set v : X := momentumGradientAt f p q
  have hpair :
      ⟪v, gradient (fun q' => poissonBracket g h p q') q⟫_ℝ =
        fderiv ℝ (fun q' => poissonBracket g h p q') q v := by
    exact (inner_gradient_right (f := fun q' => poissonBracket g h p q') (x := v) (y := q))
  rw [hpair]
  have hgq := differentiableAt_positionGradient_wrt_position g p q hg
  have hhp := differentiableAt_momentumGradient_wrt_position h p q hh
  have hgp := differentiableAt_momentumGradient_wrt_position g p q hg
  have hhq := differentiableAt_positionGradient_wrt_position h p q hh
  have h1 :
      fderiv ℝ (fun q' =>
          ⟪gradient (fun q'' => g p q'') q', gradient (fun p' => h p' q') p⟫_ℝ) q v =
        ⟪gradient (fun q'' => g p q'') q, fderiv ℝ (fun q' => gradient (fun p' => h p' q') p) q v⟫_ℝ +
        ⟪fderiv ℝ (fun q' => gradient (fun q'' => g p q'') q') q v, gradient (fun p' => h p' q) p⟫_ℝ :=
    fderiv_inner_apply (𝕜 := ℝ) hgq hhp v
  have h2 :
      fderiv ℝ (fun q' =>
          ⟪gradient (fun p' => g p' q') p, gradient (fun q'' => h p q'') q'⟫_ℝ) q v =
        ⟪gradient (fun p' => g p' q) p, fderiv ℝ (fun q' => gradient (fun q'' => h p q'') q') q v⟫_ℝ +
        ⟪fderiv ℝ (fun q' => gradient (fun p' => g p' q') p) q v, gradient (fun q'' => h p q'') q⟫_ℝ :=
    fderiv_inner_apply (𝕜 := ℝ) hgp hhq v
  have t1' :
      ⟪gradient (fun q'' => g p q'') q,
          fderiv ℝ (fun q' => gradient (fun p' => h p' q') p) q v⟫_ℝ =
        secondFDerivProd (Function.uncurry h) (p, q) (0, v)
          (positionGradientAt g p q, 0) := by
    rw [real_inner_comm]
    simpa [positionGradientAt] using
      (inner_fderiv_momentumGradient_wrt_position h p q v (positionGradientAt g p q) hh)
  have t2' :
      ⟪fderiv ℝ (fun q' => gradient (fun q'' => g p q'') q') q v,
          gradient (fun p' => h p' q) p⟫_ℝ =
        secondFDerivProd (Function.uncurry g) (p, q) (0, v)
          (0, momentumGradientAt h p q) := by
    simpa [momentumGradientAt] using
      (inner_fderiv_positionGradient_wrt_position g p q v (momentumGradientAt h p q) hg)
  have t3' :
      ⟪gradient (fun p' => g p' q) p,
          fderiv ℝ (fun q' => gradient (fun q'' => h p q'') q') q v⟫_ℝ =
        secondFDerivProd (Function.uncurry h) (p, q) (0, v)
          (0, momentumGradientAt g p q) := by
    rw [real_inner_comm]
    simpa [momentumGradientAt] using
      (inner_fderiv_positionGradient_wrt_position h p q v (momentumGradientAt g p q) hh)
  have t4' :
      ⟪fderiv ℝ (fun q' => gradient (fun p' => g p' q') p) q v,
          gradient (fun q'' => h p q'') q⟫_ℝ =
        secondFDerivProd (Function.uncurry g) (p, q) (0, v)
          (positionGradientAt h p q, 0) := by
    simpa [positionGradientAt] using
      (inner_fderiv_momentumGradient_wrt_position g p q v (positionGradientAt h p q) hg)
  have hBapply : fderiv ℝ (fun q' => poissonBracket g h p q') q v =
      fderiv ℝ (fun q' =>
          ⟪gradient (fun q'' => g p q'') q', gradient (fun p' => h p' q') p⟫_ℝ) q v -
        fderiv ℝ (fun q' =>
          ⟪gradient (fun p' => g p' q') p, gradient (fun q'' => h p q'') q'⟫_ℝ) q v := by
    simp only [poissonBracket]
    change (fderiv ℝ
        ((fun q' => ⟪gradient (fun q'' => g p q'') q', gradient (fun p' => h p' q') p⟫_ℝ) -
          (fun q' => ⟪gradient (fun p' => g p' q') p, gradient (fun q'' => h p q'') q'⟫_ℝ)) q) v =
      _
    rw [fderiv_sub (hgq.inner (𝕜 := ℝ) hhp) (hgp.inner (𝕜 := ℝ) hhq)]
    rfl
  rw [hBapply, h1, h2, t1', t2', t3', t4']
  abel

/-- Full expansion of one doubly nested Poisson bracket into Hessian contractions. -/
lemma poissonBracket_poissonBracket_eq_hessian_expansion
    (f g h : X → X → ℝ) (p q : X)
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    poissonBracket f (fun p' q' => poissonBracket g h p' q') p q =
      (secondFDerivProd (Function.uncurry g) (p, q)
          (positionGradientAt f p q, 0) (0, momentumGradientAt h p q) +
        secondFDerivProd (Function.uncurry h) (p, q)
          (positionGradientAt f p q, 0) (positionGradientAt g p q, 0) -
        secondFDerivProd (Function.uncurry g) (p, q)
          (positionGradientAt f p q, 0) (positionGradientAt h p q, 0) -
        secondFDerivProd (Function.uncurry h) (p, q)
          (positionGradientAt f p q, 0) (0, momentumGradientAt g p q)) -
      (secondFDerivProd (Function.uncurry g) (p, q)
          (0, momentumGradientAt f p q) (0, momentumGradientAt h p q) +
        secondFDerivProd (Function.uncurry h) (p, q)
          (0, momentumGradientAt f p q) (positionGradientAt g p q, 0) -
        secondFDerivProd (Function.uncurry g) (p, q)
          (0, momentumGradientAt f p q) (positionGradientAt h p q, 0) -
        secondFDerivProd (Function.uncurry h) (p, q)
          (0, momentumGradientAt f p q) (0, momentumGradientAt g p q)) := by
  have hL := inner_positionGradient_gradient_momentum_poissonBracket f g h p q hg hh
  have hR := inner_momentumGradient_gradient_position_poissonBracket f g h p q hg hh
  -- Expand only the outer bracket; keep the inner `{g,h}` folded for `hL`/`hR`.
  change ⟪positionGradientAt f p q, gradient (fun p' => poissonBracket g h p' q) p⟫_ℝ -
      ⟪momentumGradientAt f p q, gradient (fun q' => poissonBracket g h p q') q⟫_ℝ = _
  rw [hL, hR]

/-- The Jacobi identity for the Poisson bracket of `C²` observables.

Proof: expand each nested bracket into eight product-Hessian contractions (24 terms), then
cancel all twelve Schwarz pairs `(u,v) ↔ (v,u)`. -/
theorem poissonBracket_jacobi (f g h : X → X → ℝ) (p q : X)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    poissonBracket f (fun p' q' => poissonBracket g h p' q') p q +
      poissonBracket g (fun p' q' => poissonBracket h f p' q') p q +
      poissonBracket h (fun p' q' => poissonBracket f g p' q') p q = 0 := by
  rw [poissonBracket_poissonBracket_eq_hessian_expansion f g h p q hg hh,
    poissonBracket_poissonBracket_eq_hessian_expansion g h f p q hh hf,
    poissonBracket_poissonBracket_eq_hessian_expansion h f g p q hf hg]
  -- One-sided Schwarz rewrites so each opposite-sign pair becomes identical.
  -- g-pairs:
  rw [secondFDerivProd_symm (Function.uncurry g) (p, q)
      (0, momentumGradientAt h p q) (positionGradientAt f p q, 0) hg]           -- C6 → A1
  rw [secondFDerivProd_symm (Function.uncurry g) (p, q)
      (positionGradientAt h p q, 0) (positionGradientAt f p q, 0) hg]           -- C2 → A3
  rw [secondFDerivProd_symm (Function.uncurry g) (p, q)
      (0, momentumGradientAt h p q) (0, momentumGradientAt f p q) hg]           -- C8 → A5
  rw [secondFDerivProd_symm (Function.uncurry g) (p, q)
      (positionGradientAt h p q, 0) (0, momentumGradientAt f p q) hg]           -- C4 → A7
  -- h-pairs:
  rw [secondFDerivProd_symm (Function.uncurry h) (p, q)
      (positionGradientAt g p q, 0) (positionGradientAt f p q, 0) hh]           -- B3 → A2
  rw [secondFDerivProd_symm (Function.uncurry h) (p, q)
      (0, momentumGradientAt g p q) (positionGradientAt f p q, 0) hh]           -- B7 → A4
  rw [secondFDerivProd_symm (Function.uncurry h) (p, q)
      (positionGradientAt g p q, 0) (0, momentumGradientAt f p q) hh]           -- B1 → A6
  rw [secondFDerivProd_symm (Function.uncurry h) (p, q)
      (0, momentumGradientAt g p q) (0, momentumGradientAt f p q) hh]           -- B5 → A8
  -- f-pairs:
  rw [secondFDerivProd_symm (Function.uncurry f) (p, q)
      (positionGradientAt h p q, 0) (positionGradientAt g p q, 0) hf]           -- C3 → B2
  rw [secondFDerivProd_symm (Function.uncurry f) (p, q)
      (0, momentumGradientAt g p q) (positionGradientAt h p q, 0) hf]           -- B6 → C1
  rw [secondFDerivProd_symm (Function.uncurry f) (p, q)
      (0, momentumGradientAt h p q) (positionGradientAt g p q, 0) hf]           -- C7 → B4
  rw [secondFDerivProd_symm (Function.uncurry f) (p, q)
      (0, momentumGradientAt h p q) (0, momentumGradientAt g p q) hf]           -- C5 → B8
  abel

end ClassicalMechanics
