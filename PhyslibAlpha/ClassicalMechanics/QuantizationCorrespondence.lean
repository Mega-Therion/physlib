/-
Copyright (c) 2026 R. W. Yett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R. W. Yett
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
public import Physlib.QuantumMechanics.Operators.Commutation
/-!

# Bridge: classical `{qᵢ,pⱼ}=δ` ↔ quantum `[xᵢ,pⱼ]=iℏ δ`

Tier 6 first rung: machine-checked pairing of the classical canonical Poisson
relations with the quantum canonical commutation relations. This records the
Dirac correspondence as a juxtaposition of two existing theorems; it does **not**
derive quantization from the classical Poisson algebra.

## i. Overview

On Euclidean phase space, `poissonBracket_position_momentum` gives
`{qᵢ, pⱼ} = δᵢⱼ`. On Schwartz space, `position_commutation_momentum` gives
`[xᵢ, pⱼ] = iℏ δᵢⱼ 𝟙`. The correspondence replaces Poisson brackets by
commutators scaled by `iℏ` (Dirac's rule). Both sides are already proved in
physlib; this file only packages them as a single Tier 6 bridge statement.

## ii. Key results

- `classical_position_momentum_poisson` : re-export of `{qᵢ,pⱼ}=δ`
- `quantum_position_momentum_commutator` : re-export of `[xᵢ,pⱼ]=iℏ δ`
- `dirac_correspondence_position_momentum` : paired statement

## iii. References

* `Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket`
* `Physlib.QuantumMechanics.Operators.Commutation`
* Dirac, *The Principles of Quantum Mechanics*, §21 (correspondence rule)

-/

@[expose] public section

open ClassicalMechanics
open QuantumMechanics
open Complex Constants
open KroneckerDelta
open Bracket
open SchwartzMap ContinuousLinearMap

namespace ClassicalMechanics

/-- Classical canonical relation: `{qᵢ, pⱼ} = δᵢⱼ` on Euclidean phase space. -/
lemma classical_position_momentum_poisson {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (p q : EuclideanSpace ℝ ι) :
    poissonBracket (fun _ q => q i) (fun p _ => p j) p q = δ[i,j] :=
  poissonBracket_position_momentum i j p q

/-- Quantum canonical commutation relation: `[xᵢ, pⱼ] = iℏ δᵢⱼ 𝟙` on Schwartz space. -/
lemma quantum_position_momentum_commutator {d : ℕ} (i j : Fin d) :
    ⁅𝐱 i, 𝐩 j⁆ = (I * ℏ) • δ[i,j] • ContinuousLinearMap.id ℂ 𝓢(Space d, ℂ) :=
  position_commutation_momentum (d := d) (i := i) (j := j)

/-- Dirac correspondence for position/momentum: the classical Poisson relation
`{qᵢ,pⱼ}=δᵢⱼ` and the quantum commutator `[xᵢ,pⱼ]=iℏ δᵢⱼ` are the two sides of the
canonical pair. This lemma packages both certificates; it does not construct a
deformation quantization functor. -/
lemma dirac_correspondence_position_momentum {d : ℕ}
    (i j : Fin d) (p q : EuclideanSpace ℝ (Fin d)) :
    poissonBracket (fun _ q => q i) (fun p _ => p j) p q = δ[i,j] ∧
      ⁅𝐱 i, 𝐩 j⁆ = (I * ℏ) • δ[i,j] • ContinuousLinearMap.id ℂ 𝓢(Space d, ℂ) :=
  ⟨classical_position_momentum_poisson i j p q,
    quantum_position_momentum_commutator (d := d) i j⟩

end ClassicalMechanics
