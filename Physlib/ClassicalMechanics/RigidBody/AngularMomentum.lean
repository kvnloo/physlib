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

end RigidBody
