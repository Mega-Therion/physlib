/-
Copyright (c) 2026 R. W. Yett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R. W. Yett
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.CanonicalSymplectic
public import PhyslibAlpha.ClassicalMechanics.MomentMap.Basic
/-!

# Bridge: coordinate `canonicalSymplectic` ↔ Alpha `planeForm`

On the plane `ℝ × ℝ` with the standard real inner product, the momentum-first coordinate
symplectic pairing of `Physlib.ClassicalMechanics.HamiltonianMechanics.CanonicalSymplectic`
coincides with Souriau's `planeForm` from the moment-map API. This file records the equality;
it does not merge the two APIs.

## i. Overview

`canonicalSymplectic ((p, q), (p', q')) = ⟪p, q'⟫ − ⟪p', q⟫` specialises on `ℝ` to
`p q' − p' q`. Commutativity of real multiplication identifies this with
`planeForm ((p, q), (p', q')) = p q' − q p'`.

## ii. Key results

- `planeForm_eq_canonicalSymplectic`
- `canonicalSymplectic_nondegenerate_plane` (instance of the Classical nondegeneracy lemma)

## iii. References

* `PhyslibAlpha.ClassicalMechanics.MomentMap.Basic` (`planeForm`, `isSymplecticForm_planeForm`)
* `Physlib.ClassicalMechanics.HamiltonianMechanics.CanonicalSymplectic`

-/

@[expose] public section

open ClassicalMechanics

namespace ClassicalMechanics

/-- On the plane, Alpha `planeForm` equals the coordinate `canonicalSymplectic`. -/
lemma planeForm_eq_canonicalSymplectic (v w : ℝ × ℝ) :
    planeForm v w = canonicalSymplectic v w := by
  -- planeForm: v.1 * w.2 - v.2 * w.1
  -- canonical: ⟪v.1, w.2⟫ - ⟪w.1, v.2⟫ = v.1 * w.2 - w.1 * v.2
  simp [planeForm, canonicalSymplectic, mul_comm]

/-- Nondegeneracy of the coordinate form on the plane (specialises the Classical lemma). -/
lemma canonicalSymplectic_nondegenerate_plane (v : ℝ × ℝ)
    (h : ∀ w, canonicalSymplectic v w = 0) : v = 0 :=
  canonicalSymplectic_nondegenerate v h

/-- Via the equality, Alpha's symplectic-form certificate for `planeForm` is the coordinate
pairing's certificate on the plane. -/
lemma planeForm_eq_canonicalSymplectic_bilin :
    (fun v w : ℝ × ℝ => planeForm v w) = fun v w => canonicalSymplectic v w := by
  funext v w
  exact planeForm_eq_canonicalSymplectic v w

end ClassicalMechanics
