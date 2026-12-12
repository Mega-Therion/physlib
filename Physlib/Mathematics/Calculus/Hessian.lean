/-
Copyright (c) 2026 R. W. Yett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R. W. Yett
-/
module

public import Physlib.Mathematics.Calculus.Gradient
public import Physlib.Mathematics.ForMathlib.FDerivCurry
/-!

# Real Hilbert Hessian transport

Scalar second Fréchet derivatives via the Riesz gradient on a real Hilbert space.

## i. Overview

Mathlib's `gradient` is the Riesz representative of the Fréchet derivative of a real-valued map
on a real Hilbert space. Differentiating the gradient vector field and pairing with a test vector
recovers the scalar Hessian (the second Fréchet derivative). This identity is the calculus input
to the Poisson-bracket Jacobi ladder: nested brackets differentiate partial gradients, and those
derivatives must be rewritten as Hessians before cyclic cancellation.

The Wirtinger Hessian in `Physlib.Mathematics.Calculus.Wirtinger.Hessian` is a different object
(mixed `∂ ∂̄` on complex field space). Nothing there applies to the real Hilbert `gradient` used
by `ClassicalMechanics.poissonBracket`.

## ii. Key results

- `secondFDeriv` : the scalar second Fréchet derivative with both directions explicit.
- `inner_fderiv_gradient_eq_secondFDeriv` : differentiating a gradient and pairing recovers the
  Hessian.
- Four product-space specializations for curried observables on `E × E` (pure and mixed
  ∂p/∂q Hessian contractions).

## iii. Table of contents

- A. The scalar second Fréchet derivative
- B. Gradient–Hessian transport
- C. Product-space specializations

## iv. References

* Mathlib, `Mathlib.Analysis.Calculus.Gradient.Basic`.
* Mathlib, `Mathlib.Analysis.Calculus.FDeriv.Symmetric` (`ContDiffAt.isSymmSndFDerivAt`).
* Physlib, `Physlib.Mathematics.ForMathlib.FDerivCurry`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- `CompleteSpace` is required for `gradient` / Riesz, but not for pure `fderiv` helpers.
set_option linter.unusedSectionVars false

/-!

## A. The scalar second Fréchet derivative

-/

/-- The scalar second Fréchet derivative of a real-valued map at `x`, evaluated on directions
`u` (outer) and `v` (inner). -/
def secondFDeriv (φ : E → ℝ) (x u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x u v

/-- Same as `secondFDeriv`, but for maps on a product space (phase space). -/
def secondFDerivProd (φ : E × E → ℝ) (x u v : E × E) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x u v

/-- Schwarz: the product Hessian is symmetric in its two directions. -/
lemma secondFDerivProd_symm (φ : E × E → ℝ) (x u v : E × E) (hφ : ContDiff ℝ 2 φ) :
    secondFDerivProd φ x u v = secondFDerivProd φ x v u := by
  simpa [secondFDerivProd] using
    (ContDiffAt.isSymmSndFDerivAt (n := 2) hφ.contDiffAt (by simp)).eq u v

/-!

## B. Gradient–Hessian transport

-/

/-- Differentiating the gradient of a `C²` real-valued map and pairing with a test vector recovers
the scalar second Fréchet derivative.

Proof strategy: avoid converting the Riesz LIE to a CLM via the finite-dimensional
`LinearEquiv.toContinuousLinearMap`. Use the LIE's `toContinuousLinearEquiv` (always available
on Hilbert space) and recover the dual pairing with `toDual_symm_apply`. -/
lemma inner_fderiv_gradient_eq_secondFDeriv (φ : E → ℝ) (x u v : E)
    (hφ : ContDiff ℝ 2 φ) :
    ⟪fderiv ℝ (fun x' => gradient φ x') x u, v⟫_ℝ = secondFDeriv φ x u v := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hφ₁ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hfderiv.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  unfold gradient secondFDeriv
  set L : StrongDual ℝ E →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun :
      (fun x' => (toDual ℝ E).symm (fderiv ℝ φ x')) = fun x' => L (fderiv ℝ φ x') := by
    funext x'
    simp [L]
  rw [hfun]
  have hcomp :
      HasFDerivAt (fun x' => L (fderiv ℝ φ x')) (L.comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    L.hasFDerivAt.comp x hφ₁.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp [L]

/-!

## C. Product-space specializations

Curried observables `g : E → E → ℝ` on phase space. The four identities below convert
partial-gradient derivatives (the terms that appear when expanding `{f,{g,h}}`) into
product Hessians of `Function.uncurry g`.

-/

/-- Differentiating `p ↦ fderiv F (p, q) δ` recovers the product Hessian in the
`(δp, 0)` outer direction. -/
lemma fderiv_fderiv_comp_inl_apply (F : E × E → ℝ) (p q δp : E) (δ : E × E)
    (hF : ContDiff ℝ 2 F) :
    fderiv ℝ (fun p' => fderiv ℝ F (p', q) δ) p δp =
      secondFDerivProd F (p, q) (δp, 0) δ := by
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (p, q) :=
    (hF1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  -- Embedding derivative is `id.prod 0`, which sends `δp ↦ (δp, 0)`.
  have hembed := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const q p)
  have hcomp :
      HasFDerivAt (fun p' => fderiv ℝ F (p', q))
        ((fderiv ℝ (fderiv ℝ F) (p, q)).comp ((ContinuousLinearMap.id ℝ E).prod 0)) p :=
    hF'.hasFDerivAt.comp p hembed
  rw [fderiv_clm_apply hcomp.differentiableAt (differentiableAt_const δ), hcomp.fderiv]
  simp [ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, secondFDerivProd]

/-- Differentiating `q ↦ fderiv F (p, q) δ` recovers the product Hessian in the
`(0, δq)` outer direction. -/
lemma fderiv_fderiv_comp_inr_apply (F : E × E → ℝ) (p q δq : E) (δ : E × E)
    (hF : ContDiff ℝ 2 F) :
    fderiv ℝ (fun q' => fderiv ℝ F (p, q') δ) q δq =
      secondFDerivProd F (p, q) (0, δq) δ := by
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (p, q) :=
    (hF1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hembed := (hasFDerivAt_const p q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q)
  have hcomp :
      HasFDerivAt (fun q' => fderiv ℝ F (p, q'))
        ((fderiv ℝ (fderiv ℝ F) (p, q)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E)))
        q :=
    hF'.hasFDerivAt.comp q hembed
  rw [fderiv_clm_apply hcomp.differentiableAt (differentiableAt_const δ), hcomp.fderiv]
  simp [ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, secondFDerivProd]

/-- The Riesz LIE as a continuous linear map (no finite-dimensional hypothesis). -/
def rieszSymmCLM : StrongDual ℝ E →L[ℝ] E :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma gradient_eq_rieszSymm (φ : E → ℝ) (x : E) :
    gradient φ x = rieszSymmCLM (fderiv ℝ φ x) := by
  simp [gradient, rieszSymmCLM]

/-- Partial position gradient is differentiable in the momentum slot. -/
lemma differentiableAt_positionGradient_wrt_momentum
    (g : E → E → ℝ) (p q : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    DifferentiableAt ℝ (fun p' => gradient (fun q' => g p' q') q) p := by
  have hfun :
      (fun p' => gradient (fun q' => g p' q') q) =
        fun p' => rieszSymmCLM (fderiv ℝ (fun q' => g p' q') q) := by
    funext p'; exact gradient_eq_rieszSymm _ _
  rw [hfun]
  exact rieszSymmCLM.differentiableAt.comp p <|
    (fderiv_uncurry_differentiable_snd_comp_fst g q hg).differentiableAt

/-- Partial momentum gradient is differentiable in the momentum slot. -/
lemma differentiableAt_momentumGradient_wrt_momentum
    (g : E → E → ℝ) (p q : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    DifferentiableAt ℝ (fun p' => gradient (fun p'' => g p'' q) p') p := by
  have hφ : ContDiff ℝ 2 (fun p'' => g p'' q) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hfun :
      (fun p' => gradient (fun p'' => g p'' q) p') =
        fun p' => rieszSymmCLM (fderiv ℝ (fun p'' => g p'' q) p') := by
    funext p'; exact gradient_eq_rieszSymm _ _
  rw [hfun]
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ (fun p'' => g p'' q)) :=
    hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact rieszSymmCLM.differentiableAt.comp p <|
    (hfderiv.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt

/-- Partial momentum gradient is differentiable in the position slot. -/
lemma differentiableAt_momentumGradient_wrt_position
    (g : E → E → ℝ) (p q : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    DifferentiableAt ℝ (fun q' => gradient (fun p' => g p' q') p) q := by
  have hfun :
      (fun q' => gradient (fun p' => g p' q') p) =
        fun q' => rieszSymmCLM (fderiv ℝ (fun p' => g p' q') p) := by
    funext q'; exact gradient_eq_rieszSymm _ _
  rw [hfun]
  exact rieszSymmCLM.differentiableAt.comp q <|
    (fderiv_uncurry_differentiable_fst_comp_snd g p hg).differentiableAt

/-- Partial position gradient is differentiable in the position slot. -/
lemma differentiableAt_positionGradient_wrt_position
    (g : E → E → ℝ) (p q : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    DifferentiableAt ℝ (fun q' => gradient (fun q'' => g p q'') q') q := by
  have hφ : ContDiff ℝ 2 (fun q'' => g p q'') :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hfun :
      (fun q' => gradient (fun q'' => g p q'') q') =
        fun q' => rieszSymmCLM (fderiv ℝ (fun q'' => g p q'') q') := by
    funext q'; exact gradient_eq_rieszSymm _ _
  rw [hfun]
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ (fun q'' => g p q'')) :=
    hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact rieszSymmCLM.differentiableAt.comp q <|
    (hfderiv.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt

/-- Pairing with a constant test vector after differentiating a vector field. -/
private lemma fderiv_inner_const_eq (ψ : E → E) (x u v : E) (hψ : DifferentiableAt ℝ ψ x) :
    ⟪fderiv ℝ ψ x u, v⟫_ℝ = fderiv ℝ (fun x' => ⟪ψ x', v⟫_ℝ) x u := by
  rw [fderiv_inner_apply (𝕜 := ℝ) hψ (differentiableAt_const v) u]
  simp

/-- Mixed: momentum derivative of a position gradient. -/
lemma inner_fderiv_positionGradient_wrt_momentum
    (g : E → E → ℝ) (p q u v : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    ⟪fderiv ℝ (fun p' => gradient (fun q' => g p' q') q) p u, v⟫_ℝ =
      secondFDerivProd (Function.uncurry g) (p, q) (u, 0) (0, v) := by
  set ψ : E → E := fun p' => gradient (fun q' => g p' q') q
  have hψ : DifferentiableAt ℝ ψ p := by
    have hfun : ψ = fun p' => rieszSymmCLM (fderiv ℝ (fun q' => g p' q') q) := by
      funext p'; exact gradient_eq_rieszSymm _ _
    rw [hfun]
    exact rieszSymmCLM.differentiableAt.comp p <|
      (fderiv_uncurry_differentiable_snd_comp_fst g q hg).differentiableAt
  rw [fderiv_inner_const_eq ψ p u v hψ]
  have hpair :
      (fun p' => ⟪ψ p', v⟫_ℝ) = fun p' => fderiv ℝ (fun q' => g p' q') q v := by
    funext p'
    simp [ψ, inner_gradient_left]
  rw [hpair]
  have hslice :
      (fun p' => fderiv ℝ (fun q' => g p' q') q v) =
        fun p' => fderiv ℝ (Function.uncurry g) (p', q) (0, v) := by
    funext p'
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) (p', q) :=
      (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    simpa [Function.uncurry] using fderiv_curry_snd (Function.uncurry g) p' q hdiff v
  rw [hslice, fderiv_fderiv_comp_inl_apply (Function.uncurry g) p q u (0, v) hg]

/-- Pure: momentum derivative of a momentum gradient. -/
lemma inner_fderiv_momentumGradient_wrt_momentum
    (g : E → E → ℝ) (p q u v : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    ⟪fderiv ℝ (fun p' => gradient (fun p'' => g p'' q) p') p u, v⟫_ℝ =
      secondFDerivProd (Function.uncurry g) (p, q) (u, 0) (v, 0) := by
  set ψ : E → E := fun p' => gradient (fun p'' => g p'' q) p'
  have hφ : ContDiff ℝ 2 (fun p'' => g p'' q) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hψ : DifferentiableAt ℝ ψ p := by
    have hfun : ψ = fun p' => rieszSymmCLM (fderiv ℝ (fun p'' => g p'' q) p') := by
      funext p'; exact gradient_eq_rieszSymm _ _
    rw [hfun]
    have hfderiv : ContDiff ℝ 1 (fderiv ℝ (fun p'' => g p'' q)) :=
      hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact rieszSymmCLM.differentiableAt.comp p <|
      (hfderiv.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  rw [fderiv_inner_const_eq ψ p u v hψ]
  have hpair :
      (fun p' => ⟪ψ p', v⟫_ℝ) = fun p' => fderiv ℝ (fun p'' => g p'' q) p' v := by
    funext p'
    simp [ψ, inner_gradient_left]
  rw [hpair]
  have hslice :
      (fun p' => fderiv ℝ (fun p'' => g p'' q) p' v) =
        fun p' => fderiv ℝ (Function.uncurry g) (p', q) (v, 0) := by
    funext p'
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) (p', q) :=
      (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    simpa [Function.uncurry, Function.curry] using
      fderiv_curry_fst (Function.uncurry g) p' q hdiff v
  rw [hslice, fderiv_fderiv_comp_inl_apply (Function.uncurry g) p q u (v, 0) hg]

/-- Mixed: position derivative of a momentum gradient. -/
lemma inner_fderiv_momentumGradient_wrt_position
    (g : E → E → ℝ) (p q v u : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    ⟪fderiv ℝ (fun q' => gradient (fun p' => g p' q') p) q v, u⟫_ℝ =
      secondFDerivProd (Function.uncurry g) (p, q) (0, v) (u, 0) := by
  set ψ : E → E := fun q' => gradient (fun p' => g p' q') p
  have hψ : DifferentiableAt ℝ ψ q := by
    have hfun : ψ = fun q' => rieszSymmCLM (fderiv ℝ (fun p' => g p' q') p) := by
      funext q'; exact gradient_eq_rieszSymm _ _
    rw [hfun]
    exact rieszSymmCLM.differentiableAt.comp q <|
      (fderiv_uncurry_differentiable_fst_comp_snd g p hg).differentiableAt
  rw [fderiv_inner_const_eq ψ q v u hψ]
  have hpair :
      (fun q' => ⟪ψ q', u⟫_ℝ) = fun q' => fderiv ℝ (fun p' => g p' q') p u := by
    funext q'
    simp [ψ, inner_gradient_left]
  rw [hpair]
  have hslice :
      (fun q' => fderiv ℝ (fun p' => g p' q') p u) =
        fun q' => fderiv ℝ (Function.uncurry g) (p, q') (u, 0) := by
    funext q'
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) (p, q') :=
      (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    simpa [Function.uncurry, Function.curry] using
      fderiv_curry_fst (Function.uncurry g) p q' hdiff u
  rw [hslice, fderiv_fderiv_comp_inr_apply (Function.uncurry g) p q v (u, 0) hg]

/-- Pure: position derivative of a position gradient. -/
lemma inner_fderiv_positionGradient_wrt_position
    (g : E → E → ℝ) (p q v u : E) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    ⟪fderiv ℝ (fun q' => gradient (fun q'' => g p q'') q') q v, u⟫_ℝ =
      secondFDerivProd (Function.uncurry g) (p, q) (0, v) (0, u) := by
  set ψ : E → E := fun q' => gradient (fun q'' => g p q'') q'
  have hφ : ContDiff ℝ 2 (fun q'' => g p q'') :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hψ : DifferentiableAt ℝ ψ q := by
    have hfun : ψ = fun q' => rieszSymmCLM (fderiv ℝ (fun q'' => g p q'') q') := by
      funext q'; exact gradient_eq_rieszSymm _ _
    rw [hfun]
    have hfderiv : ContDiff ℝ 1 (fderiv ℝ (fun q'' => g p q'')) :=
      hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact rieszSymmCLM.differentiableAt.comp q <|
      (hfderiv.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  rw [fderiv_inner_const_eq ψ q v u hψ]
  have hpair :
      (fun q' => ⟪ψ q', u⟫_ℝ) = fun q' => fderiv ℝ (fun q'' => g p q'') q' u := by
    funext q'
    simp [ψ, inner_gradient_left]
  rw [hpair]
  have hslice :
      (fun q' => fderiv ℝ (fun q'' => g p q'') q' u) =
        fun q' => fderiv ℝ (Function.uncurry g) (p, q') (0, u) := by
    funext q'
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) (p, q') :=
      (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    simpa [Function.uncurry, Function.curry] using
      fderiv_curry_snd (Function.uncurry g) p q' hdiff u
  rw [hslice, fderiv_fderiv_comp_inr_apply (Function.uncurry g) p q v (0, u) hg]
