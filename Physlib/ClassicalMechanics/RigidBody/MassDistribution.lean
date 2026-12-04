/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.Space.SmoothFunctions
public import Physlib.Meta.Informal.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
/-!

# Rigid-body mass distributions

Mass, centre of mass and inertia for a rigid body.

## i. Overview

A rigid body is one where the distance and relative orientation between particles does not change.
In other words, the body remains undeformed.

In this module we will define the basic properties of a rigid body, including
- mass
- center of mass
- inertia tensor
- inertia tensor about an arbitrary point

The moments of the last are taken about the given point rather than about the origin of the
reference frame. The parallel-axis theorem expresses it in terms of the inertia tensor about the
centre of mass.

## ii. Key results

* `RigidBody.rho_coord_sub_centerOfMass`: the centred first moment vanishes.
* `RigidBody.inertiaTensorAbout_eq_centerOfMass_add_pointMass`: the parallel-axis formula.

## iii. Table of contents

* A. Mass and moments of inertia

## iv. References

* Landau and Lifshitz, Mechanics, page 100, Section 32. [ref: landau_mechanics]
-/

@[expose] public section

open Manifold InnerProductSpace
open Space (cmap cmap_apply)

TODO "The definition of a rigid body is currently defined via linear maps
  from the space of smooth functions to ℝ. When possible, it should be change
  to *continuous* linear maps. "

/-!

## A. Mass and moments of inertia

-/

/-- A rigid body defined by its mass distribution. -/
structure RigidBody (d : ℕ) where
  /-- The mass distribution of the rigid body. -/
  ρ : C^⊤⟮𝓘(ℝ, Space d), Space d; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] ℝ

namespace RigidBody

/-- The total mass of the rigid body. -/
noncomputable def mass {d : ℕ} (R : RigidBody d) : ℝ := R.ρ ⟨fun _ => 1, contMDiff_const⟩

/-- The mass distribution applied to the constant function `1` is the total mass. -/
@[simp]
lemma rho_one {d : ℕ} (R : RigidBody d) :
    R.ρ (1 : C^⊤⟮𝓘(ℝ, Space d), Space d; 𝓘(ℝ, ℝ), ℝ⟯) = R.mass := rfl

/-- The center of mass of the rigid body. -/
noncomputable def centerOfMass {d : ℕ} (R : RigidBody d) : Space d := ⟨fun i =>
  (1 / R.mass) • R.ρ ⟨fun x => x i, ContDiff.contMDiff <| by fun_prop⟩⟩

/-- The inertia tensor of the rigid body. -/
noncomputable def inertiaTensor {d : ℕ} (R : RigidBody d) :
    Matrix (Fin d) (Fin d) ℝ := fun i j =>
  R.ρ ⟨fun x => (if i = j then 1 else 0) * ∑ k : Fin d, (x k)^2 - x i * x j,
    ContDiff.contMDiff <| by fun_prop⟩

lemma inertiaTensor_symmetric {d : ℕ} (R : RigidBody d) (i j : Fin d) :
    R.inertiaTensor i j = R.inertiaTensor j i := by
  simp only [inertiaTensor, eq_comm, mul_comm]

/-- The first moment of the mass distribution about its own centre of mass vanishes:
for nonzero mass, `ρ` of the centred `j`-th coordinate function is zero. -/
lemma rho_coord_sub_centerOfMass {d : ℕ} (R : RigidBody d) (h : R.mass ≠ 0) (j : Fin d) :
    R.ρ (cmap (fun y => y j - R.centerOfMass j) (by fun_prop)) = 0 := by
  have hsplit : cmap (fun y => y j - R.centerOfMass j) (by fun_prop)
        = cmap (fun y => y j) (by fun_prop)
          - R.centerOfMass j • (1 : C^⊤⟮𝓘(ℝ, Space d), Space d; 𝓘(ℝ, ℝ), ℝ⟯) := by
    ext y
    simp only [cmap_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_one, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have hcoord : R.ρ (cmap (fun y => y j) (by fun_prop)) = R.mass * R.centerOfMass j := by
    have hc : R.centerOfMass j = (1 / R.mass) • R.ρ (cmap (fun y => y j) (by fun_prop)) := rfl
    rw [hc, smul_eq_mul, one_div, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [hsplit, map_sub, map_smul, R.rho_one, hcoord, smul_eq_mul]
  ring

/-- The inertia tensor of the rigid body about the point `p`, that is with the moments taken
about `p` rather than about the origin of the reference frame. Taking `p` to be the origin
recovers `RigidBody.inertiaTensor`, see `RigidBody.inertiaTensorAbout_zero`. -/
noncomputable def inertiaTensorAbout {d : ℕ} (R : RigidBody d) (p : Space d) :
    Matrix (Fin d) (Fin d) ℝ := fun i j =>
  R.ρ (cmap (fun y => (if i = j then 1 else 0) * ∑ k : Fin d, (y k - p k) ^ 2
    - (y i - p i) * (y j - p j)) (by fun_prop))

/-- The `(i, j)` entry of the inertia tensor about `p` as a moment of the mass distribution. -/
lemma inertiaTensorAbout_apply {d : ℕ} (R : RigidBody d) (p : Space d) (i j : Fin d) :
    R.inertiaTensorAbout p i j = R.ρ (cmap (fun y => (if i = j then 1 else 0) *
      ∑ k : Fin d, (y k - p k) ^ 2 - (y i - p i) * (y j - p j)) (by fun_prop)) := rfl

/-- The inertia tensor about the origin is the inertia tensor. -/
@[simp]
lemma inertiaTensorAbout_zero {d : ℕ} (R : RigidBody d) :
    R.inertiaTensorAbout 0 = R.inertiaTensor := by
  ext i j
  simp [inertiaTensorAbout, inertiaTensor, cmap]

/-- The inertia tensor about any point is symmetric. -/
lemma inertiaTensorAbout_symmetric {d : ℕ} (R : RigidBody d) (p : Space d) (i j : Fin d) :
    R.inertiaTensorAbout p i j = R.inertiaTensorAbout p j i := by
  simp only [inertiaTensorAbout, eq_comm, mul_comm]

/-- The integrand of the inertia tensor about `p` splits into the integrand about the centre of
mass, terms linear in the centred coordinates `y − c`, and a constant built from the
displacement `c − p`. -/
lemma inertiaTensorAbout_integrand_split {d : ℕ} (R : RigidBody d) (p : Space d) (i j : Fin d) :
    cmap (fun y => (if i = j then 1 else 0) * ∑ k : Fin d, (y k - p k) ^ 2
        - (y i - p i) * (y j - p j)) (by fun_prop)
      = cmap (fun y => (if i = j then 1 else 0) * ∑ k : Fin d, (y k - R.centerOfMass k) ^ 2
            - (y i - R.centerOfMass i) * (y j - R.centerOfMass j)) (by fun_prop)
        + ∑ k : Fin d, (2 * (if i = j then 1 else 0) * (R.centerOfMass k - p k)) •
            cmap (fun y => y k - R.centerOfMass k) (by fun_prop)
        - (R.centerOfMass j - p j) • cmap (fun y => y i - R.centerOfMass i) (by fun_prop)
        - (R.centerOfMass i - p i) • cmap (fun y => y j - R.centerOfMass j) (by fun_prop)
        + ((if i = j then 1 else 0) * ∑ k : Fin d, (R.centerOfMass k - p k) ^ 2
            - (R.centerOfMass i - p i) * (R.centerOfMass j - p j)) •
          (1 : C^⊤⟮𝓘(ℝ, Space d), Space d; 𝓘(ℝ, ℝ), ℝ⟯) := by
  ext y
  simp only [cmap_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply]
  rw [← ContMDiffMap.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [ContMDiffMap.coeFnAddMonoidHom_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
    cmap_apply, smul_eq_mul]
  have hlin (a : ℝ) : ∑ k : Fin d, a * (R.centerOfMass k - p k) * (y k - R.centerOfMass k)
      = a * ∑ k : Fin d, (R.centerOfMass k - p k) * (y k - R.centerOfMass k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsum : ∑ k : Fin d, (y k - p k) ^ 2
      = ∑ k : Fin d, ((y k - R.centerOfMass k) ^ 2
        + 2 * (R.centerOfMass k - p k) * (y k - R.centerOfMass k)
        + (R.centerOfMass k - p k) ^ 2) := Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, hlin, hlin]
  ring

/-- **The parallel-axis theorem**: the inertia tensor about a point `p` is the inertia tensor
about the centre of mass `c` plus the inertia tensor about `p` of a point particle carrying the
total mass of the body and sitting at `c`, that is `M (|c − p|² 1 − (c − p) ⊗ (c − p))`. -/
theorem inertiaTensorAbout_eq_centerOfMass_add_pointMass {d : ℕ} (R : RigidBody d) (h : R.mass ≠ 0)
    (p : Space d) :
    R.inertiaTensorAbout p = R.inertiaTensorAbout R.centerOfMass
      + R.mass • (⟪R.centerOfMass - p, R.centerOfMass - p⟫_ℝ • (1 : Matrix (Fin d) (Fin d) ℝ)
        - Matrix.vecMulVec ⇑(R.centerOfMass - p) ⇑(R.centerOfMass - p)) := by
  ext i j
  rw [inertiaTensorAbout_apply, inertiaTensorAbout_integrand_split R p i j, map_add, map_sub,
    map_sub, map_add, map_sum, ← inertiaTensorAbout_apply]
  simp only [map_smul, R.rho_coord_sub_centerOfMass h, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, R.rho_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Space.inner_eq_sum, Space.sub_apply, pow_two]
  ring

/-- The inertia tensor about the origin is the inertia tensor about the centre of mass `c` plus
`M (|c|² 1 − c ⊗ c)`. -/
lemma inertiaTensor_eq_centerOfMass_add_pointMass {d : ℕ} (R : RigidBody d) (h : R.mass ≠ 0) :
    R.inertiaTensor = R.inertiaTensorAbout R.centerOfMass
      + R.mass • (⟪R.centerOfMass, R.centerOfMass⟫_ℝ • (1 : Matrix (Fin d) (Fin d) ℝ)
        - Matrix.vecMulVec ⇑R.centerOfMass ⇑R.centerOfMass) := by
  simpa using R.inertiaTensorAbout_eq_centerOfMass_add_pointMass h 0

end RigidBody
