/-
Copyright (c) 2026 R. W. Yett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R. W. Yett
-/
module

public import Physlib.Electromagnetism.Dynamics.Hamiltonian
/-!

# Bridge: classical Legendre Hamilton ↔ EM field Hamiltonian

Tier 6 second rung: the electromagnetic Hamiltonian density is the same Legendre
transform shape used in classical mechanics — `H = π · q̇ − L` — and its canonical
momentum is identified with the electric field. This pairs the EM dynamics API with
the Classical→Hamilton spine; it does not construct a field-theoretic Poisson bracket
on the space of potentials.

## i. Overview

In particle mechanics the Hamiltonian is the Legendre transform of the Lagrangian.
In electromagnetism, `ElectromagneticPotential.hamiltonian` is defined as

`∑_μ π_μ (∂₀ A)^μ − L(A, ∂A)`,

with `π = canonicalMomentum` the fibre derivative of `L` in the time-velocity of `A`.
Under ContDiff-2 of `A`, `π` specialises to a multiple of the electric field
(`canonicalMomentum_eq_electricField`), and `H` becomes the familiar field energy
plus interaction terms (`hamiltonian_eq_electricField_magneticField`).

The classical spine supplies the symplectic/Poisson layer for finite-dimensional
phase space; this bridge records that EM already follows the same Legendre template.

## ii. Key results

- `electromagnetic_hamiltonian_legendre_form` : `H = ∑ π_μ ∂₀A^μ − L` (definitional)
- `electromagnetic_canonicalMomentum_eq_electricField` : re-export under ContDiff 2
- `electromagnetic_hamiltonian_field_energy` : re-export of E/B form
- `legendre_hamilton_template_em` : packaged bridge certificate

## iii. References

* `Physlib.Electromagnetism.Dynamics.Hamiltonian`
* Jackson, *Classical Electrodynamics*, §12.2 (field Hamiltonian)

-/

@[expose] public section

namespace ClassicalMechanics

open Electromagnetism
open ElectromagneticPotential
open SpaceTime
open InnerProductSpace
open ContDiff

/-- EM Hamiltonian density is the Legendre transform `∑ π_μ ∂₀A^μ − L`. -/
lemma electromagnetic_hamiltonian_legendre_form {d : ℕ}
    (𝓕 : FreeSpace) (A : ElectromagneticPotential d)
    (J : LorentzCurrentDensity d) (x : SpaceTime d) :
    A.hamiltonian 𝓕 J x =
      ∑ μ, A.canonicalMomentum 𝓕 J x μ * ∂_ (Sum.inl 0) A x μ - lagrangian 𝓕 A J x :=
  rfl

/-- Under ContDiff-2 of the potential, EM canonical momentum is (minus) the electric
field on spatial slots and vanishes on the time slot. -/
lemma electromagnetic_canonicalMomentum_eq_electricField {d : ℕ}
    {𝓕 : FreeSpace} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ 2 A) (J : LorentzCurrentDensity d) :
    A.canonicalMomentum 𝓕 J = fun x => ⟨fun μ =>
      match μ with
      | Sum.inl 0 => 0
      | Sum.inr i => - (1/(𝓕.μ₀ * 𝓕.c)) * A.electricField 𝓕.c (x.time 𝓕.c) x.space i⟩ :=
  canonicalMomentum_eq_electricField A hA J

/-- The EM Hamiltonian equals the field energy density in terms of `E` and the
magnetic field matrix, plus scalar-potential / current interaction terms. -/
lemma electromagnetic_hamiltonian_field_energy {d : ℕ}
    {𝓕 : FreeSpace} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ 2 A) (J : LorentzCurrentDensity d) (x : SpaceTime d) :
    A.hamiltonian 𝓕 J x =
      1/2 * 𝓕.ε₀ * (‖A.electricField 𝓕.c (x.time 𝓕.c) x.space‖ ^ 2
        + 𝓕.c ^ 2 / 2 * ∑ i, ∑ j, ‖A.magneticFieldMatrix 𝓕.c (x.time 𝓕.c) x.space (i, j)‖ ^ 2)
      + 𝓕.ε₀ * ⟪A.electricField 𝓕.c (x.time 𝓕.c) x.space,
          Space.grad (A.scalarPotential 𝓕.c (x.time 𝓕.c) ·) x.space⟫_ℝ
      + A.scalarPotential 𝓕.c (x.time 𝓕.c) x.space * J.chargeDensity 𝓕.c (x.time 𝓕.c) x.space
      - ∑ i, A.vectorPotential 𝓕.c (x.time 𝓕.c) x.space i *
          J.currentDensity 𝓕.c (x.time 𝓕.c) x.space i :=
  hamiltonian_eq_electricField_magneticField A hA J x

/-- Bridge certificate: EM dynamics uses the classical Legendre Hamilton template
`H = π·q̇ − L`, with `π` identified with the electric field under ContDiff 2. -/
lemma legendre_hamilton_template_em {d : ℕ}
    {𝓕 : FreeSpace} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ 2 A) (J : LorentzCurrentDensity d) (x : SpaceTime d) :
    A.hamiltonian 𝓕 J x =
        ∑ μ, A.canonicalMomentum 𝓕 J x μ * ∂_ (Sum.inl 0) A x μ - lagrangian 𝓕 A J x ∧
      A.canonicalMomentum 𝓕 J =
        fun y => ⟨fun μ =>
          match μ with
          | Sum.inl 0 => 0
          | Sum.inr i => - (1/(𝓕.μ₀ * 𝓕.c)) * A.electricField 𝓕.c (y.time 𝓕.c) y.space i⟩ :=
  ⟨electromagnetic_hamiltonian_legendre_form 𝓕 A J x,
    electromagnetic_canonicalMomentum_eq_electricField A hA J⟩

end ClassicalMechanics
