/-
Copyright (c) 2026 Giuseppe Sorge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giuseppe Sorge
-/
module

public import Physlib.ClassicalMechanics.RigidBody.AngularVelocity
public import Physlib.Mathematics.Modules.CrossProduct
/-!

# Angular momentum of a rigid body

For a rigid body rotating with angular velocity `ω` about its reference point, each body point at
position `r` moves with velocity `ω × r`, so the body's angular momentum about that point is
`L = ∫ r × (ω × r) dm`. Expanding the double cross product,
`r × (ω × r) = |r|² ω − (r · ω) r`, shows that `L` is linear in `ω` with matrix the inertia tensor:
`L = I ω`.

For a moving body, the angular momentum about a fixed point also has an orbital part:
the cross product of the displacement to the centre of mass with the total linear momentum.

## References

* Landau and Lifshitz, Mechanics, Section 32. [ref: landau_mechanics]
-/

@[expose] public section

open Manifold Matrix Time RigidBody
open Space (cmap cmap_apply)

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

namespace RigidBody

/-- The angular momentum `L = ∫ r × (ω × r) dm` of a rigid body rotating with angular velocity `ω`
about its reference point (each body point at `r` moving with velocity `ω × r`). Its `i`-th
component is `ρ` applied to the scalar field `[r × (ω × r)]ᵢ`. -/
noncomputable def angularMomentum (R : RigidBody 3) (ω : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  R.ρ ⟨fun x => ((x : Fin 3 → ℝ) ⨯₃ (ω ⨯₃ (x : Fin 3 → ℝ))) i, ContDiff.contMDiff <| by
    have h : (fun x : Space 3 => ((x : Fin 3 → ℝ) ⨯₃ (ω ⨯₃ (x : Fin 3 → ℝ))) i)
        = fun x => (∑ k, (x k) ^ 2) * ω i - (∑ j, x j * ω j) * x i :=
      funext fun x => cross_cross_self_apply (x : Fin 3 → ℝ) ω i
    rw [h]; fun_prop⟩

/-- The angular momentum of a body rotating about `p`, computed by integrating
`(x − p) × (ω × (x − p))` against its mass distribution. -/
noncomputable def angularMomentumAbout (R : RigidBody 3) (p : Space 3) (ω : Fin 3 → ℝ) :
    Fin 3 → ℝ := fun i =>
  R.ρ (cmap (fun x => ((fun j => x j - p j) ⨯₃ (ω ⨯₃ fun j => x j - p j)) i) (by
    simp only [cross_cross_self_apply, Fin.sum_univ_three]
    fun_prop))

/-- The angular momentum of pure rotation about `p` is the inertia tensor about `p` applied
to the angular velocity. -/
lemma angularMomentumAbout_eq_inertiaTensorAbout_mulVec
    (R : RigidBody 3) (p : Space 3) (ω : Fin 3 → ℝ) :
    R.angularMomentumAbout p ω = R.inertiaTensorAbout p *ᵥ ω := by
  funext i
  simp only [angularMomentumAbout, mulVec, dotProduct, inertiaTensorAbout_apply]
  simp_rw [mul_comm _ (ω _), ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  ext x
  simp only [← ContMDiffMap.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [ContMDiffMap.coeFnAddMonoidHom_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
    cmap_apply, smul_eq_mul, cross_cross_self_apply]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- The angular momentum of a rigid body equals its inertia tensor applied to the angular velocity:
`L = I ω`. -/
theorem angularMomentum_eq_inertiaTensor_mulVec (R : RigidBody 3) (ω : Fin 3 → ℝ) :
    R.angularMomentum ω = R.inertiaTensor *ᵥ ω := by
  rw [← R.inertiaTensorAbout_zero, ← R.angularMomentumAbout_eq_inertiaTensorAbout_mulVec]
  funext i
  simp only [angularMomentum, angularMomentumAbout, Space.zero_apply, sub_zero]
  rfl

/-- The angular momentum density of the affine velocity field `v + ω × (x − c)` is smooth. -/
lemma contDiff_angularMomentum_affine (p c : Space 3) (v ω : Fin 3 → ℝ) (i : Fin 3) :
    ContDiff ℝ ⊤ fun x : Space 3 =>
      ((fun j => x j - p j) ⨯₃ (v + (ω ⨯₃ fun j => x j - c j))) i := by
  apply contDiff_cross_component
  · intro j
    fun_prop
  · intro j
    simp only [Pi.add_apply]
    apply contDiff_const.add
    apply contDiff_cross_component
    · exact fun _ => contDiff_const
    · intro k
      fun_prop

/-- At fixed time, the angular momentum density of an affine rigid velocity field splits
into its rotational part about the centre, its orbital part, and terms linear in `x − c`. -/
private lemma angularMomentum_affine_integrand (p c : Space 3) (v ω : Fin 3 → ℝ) (i : Fin 3) :
    cmap (fun x => ((fun j => x j - p j) ⨯₃ (v + (ω ⨯₃ fun j => x j - c j))) i)
      (contDiff_angularMomentum_affine p c v ω i)
      = cmap (fun x => ((fun j => x j - c j) ⨯₃ (ω ⨯₃ fun j => x j - c j)) i)
          (by
            simp only [cross_cross_self_apply, Fin.sum_univ_three]
            fun_prop)
        + (((fun j => c j - p j) ⨯₃ v) i) •
          (1 : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯)
        + ∑ j : Fin 3, (((Pi.single j (1 : ℝ)) ⨯₃ v) i
            + (((fun j => c j - p j) ⨯₃ (ω ⨯₃ Pi.single j (1 : ℝ))) i)) •
          cmap (fun x => x j - c j) (by fun_prop) := by
  ext x
  simp only [ContMDiffMap.coe_add, Pi.add_apply]
  simp only [← ContMDiffMap.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [ContMDiffMap.coeFnAddMonoidHom_apply, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, cmap_apply]
  fin_cases i <;>
    simp [Fin.sum_univ_three, cross_apply, Pi.single_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Integrating the angular momentum density for the field `v + ω × (x − c)` gives the
orbital and spin angular momenta, since the first moment about `c` vanishes. -/
lemma rho_angularMomentum_affine (R : RigidBody 3) (h : R.mass ≠ 0) (p : Space 3)
    (v ω : Fin 3 → ℝ) (i : Fin 3) :
    R.ρ (cmap (fun x => ((fun j => x j - p j) ⨯₃ (v + (ω ⨯₃ fun j => x j - R.centerOfMass j))) i)
      (contDiff_angularMomentum_affine p R.centerOfMass v ω i)) =
      (((fun j => R.centerOfMass j - p j) ⨯₃ (R.mass • v))
        + R.inertiaTensorAbout R.centerOfMass *ᵥ ω) i := by
  rw [angularMomentum_affine_integrand, map_add, map_add, map_smul, R.rho_one, map_sum]
  simp only [map_smul, R.rho_coord_sub_centerOfMass h, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Pi.add_apply]
  rw [Pi.smul_apply, smul_eq_mul, add_comm, mul_comm _ R.mass]
  congr 1
  exact congrFun (R.angularMomentumAbout_eq_inertiaTensorAbout_mulVec R.centerOfMass ω) i

end RigidBody

namespace RigidBodyMotion

/-- For differentiable rigid motion, the angular momentum density about `p` is a smooth
function of the material point. -/
lemma contDiff_point_angularMomentum (M : RigidBodyMotion 3) (t : Time) (p : Space 3)
    (hR : DifferentiableAt ℝ (fun s => (M.orientation s).1) t)
    (hX : DifferentiableAt ℝ M.comTrajectory t) (i : Fin 3) :
    ContDiff ℝ ⊤ fun y : Space 3 =>
      ((fun j => M.displacement t y j - p j) ⨯₃ (M.velocity y t : Fin 3 → ℝ)) i := by
  apply contDiff_cross_component
  · exact fun j => ((Space.eval_contDiff j).comp (M.displacement_contDiff t)).sub contDiff_const
  · intro j
    simp only [← M.velocityClosedForm_eq_velocity_at t hR hX, velocityClosedForm_apply,
      Matrix.mulVec, dotProduct]
    fun_prop

/-- The angular momentum about a point `p` is the mass integral of
`(x − p) × v`. It decomposes as `(X_CM − p) × (M V_CM) + I_CM ω`, with all vectors
and the centre-of-mass inertia tensor expressed in inertial-frame axes. -/
lemma angular_momentum_about_point (M : RigidBodyMotion 3) (t : Time) (p : Space 3)
    (h : M.mass ≠ 0) (hR : DifferentiableAt ℝ (fun s => (M.orientation s).1) t)
    (hX : DifferentiableAt ℝ M.comTrajectory t) :
    (fun i => M.ρ (cmap (fun y =>
      ((fun j => M.displacement t y j - p j) ⨯₃ (M.velocity y t : Fin 3 → ℝ)) i)
      (M.contDiff_point_angularMomentum t p hR hX i))) =
      ((fun j => M.comTrajectory t j - p j) ⨯₃ (M.mass • (M.centerOfMassVelocity t : Fin 3 → ℝ)))
      + (M.massDistribution t).inertiaTensorAbout (M.comTrajectory t) *ᵥ M.angularVelocity t := by
  funext i
  rw [← M.massDistribution_centerOfMass t h, ← M.massDistribution_mass t,
    ← (M.massDistribution t).rho_angularMomentum_affine
      (by simpa using h) p (M.centerOfMassVelocity t : Fin 3 → ℝ) (M.angularVelocity t) i,
    M.massDistribution_rho_cmap]
  congr 1
  ext y
  simp only [cmap_apply, M.massDistribution_centerOfMass t h,
    M.velocity_eq_angularVelocity_at y t hR hX]

end RigidBodyMotion
