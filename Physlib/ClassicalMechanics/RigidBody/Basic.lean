/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.Space.SmoothFunctions
public import Physlib.Meta.Informal.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Analysis.Matrix.Spectrum
/-!

# Rigid bodies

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

## References

* Landau and Lifshitz, Mechanics, page 100, Section 32. [ref: landau_mechanics]
-/

@[expose] public section

open Manifold InnerProductSpace
open Space (cmap cmap_apply)

TODO "The definition of a rigid body is currently defined via linear maps
  from the space of smooth functions to ℝ. When possible, it should be change
  to *continuous* linear maps. "

/-- A Rigid body defined by its mass distribution. -/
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

/-- The inertia tensor about any point is real symmetric (Hermitian). -/
lemma inertiaTensorAbout_isHermitian {d : ℕ} (R : RigidBody d) (p : Space d) :
    (R.inertiaTensorAbout p).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, R.inertiaTensorAbout_symmetric]

/-- The inertia tensor about the origin is real symmetric (Hermitian). -/
lemma inertiaTensor_isHermitian {d : ℕ} (R : RigidBody d) :
    R.inertiaTensor.IsHermitian := by
  simpa using R.inertiaTensorAbout_isHermitian 0

private lemma inertiaTensorAbout_quad_integrand {d : ℕ} (p y : Space d) (u : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, u i * u j * ((if i = j then 1 else 0) *
      ∑ k : Fin d, (y k - p k) ^ 2 - (y i - p i) * (y j - p j)) =
      (∑ k : Fin d, (y k - p k) ^ 2) * (∑ k : Fin d, u k ^ 2)
        - (∑ k : Fin d, (y k - p k) * u k) ^ 2 := by
  have hsub (i j : Fin d) :
      u i * u j * ((if i = j then 1 else 0) * ∑ k : Fin d, (y k - p k) ^ 2
        - (y i - p i) * (y j - p j)) =
      u i * u j * ((if i = j then 1 else 0) * ∑ k : Fin d, (y k - p k) ^ 2)
        - u i * u j * ((y i - p i) * (y j - p j)) := mul_sub _ _ _
  simp_rw [hsub, Finset.sum_sub_distrib]
  congr 1
  · trans ∑ i : Fin d, u i ^ 2 * ∑ k : Fin d, (y k - p k) ^ 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [pow_two]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [← Finset.sum_mul, mul_comm]
  · symm
    rw [pow_two, Finset.sum_mul]
    calc ∑ i : Fin d, (y i - p i) * u i * ∑ j : Fin d, (y j - p j) * u j
        = ∑ i : Fin d, ∑ j : Fin d, (y i - p i) * u i * ((y j - p j) * u j) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, u i * u j * ((y i - p i) * (y j - p j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form of the inertia tensor about `p` evaluated on `u` equals the mass integral
of `|y - p|² |u|² - ⟨y - p, u⟩²`. -/
lemma dotProduct_inertiaTensorAbout_mulVec {d : ℕ} (R : RigidBody d) (p : Space d)
    (u : Fin d → ℝ) :
    u ⬝ᵥ (R.inertiaTensorAbout p).mulVec u =
      R.ρ (cmap (fun y => (∑ k : Fin d, (y k - p k) ^ 2) * (∑ k : Fin d, u k ^ 2)
        - (∑ k : Fin d, (y k - p k) * u k) ^ 2) (by fun_prop)) := by
  have hrow (i : Fin d) :
      u i * ((R.inertiaTensorAbout p).mulVec u i) =
      R.ρ (∑ j : Fin d, (u i * u j) • cmap (fun y => (if i = j then 1 else 0) *
        ∑ k : Fin d, (y k - p k) ^ 2 - (y i - p i) * (y j - p j)) (by fun_prop)) := by
    simp only [Matrix.mulVec, dotProduct, inertiaTensorAbout_apply, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  calc u ⬝ᵥ (R.inertiaTensorAbout p).mulVec u
      = ∑ i : Fin d, u i * ((R.inertiaTensorAbout p).mulVec u i) := rfl
    _ = ∑ i : Fin d, R.ρ (∑ j : Fin d, (u i * u j) • cmap (fun y => (if i = j then 1 else 0) *
          ∑ k : Fin d, (y k - p k) ^ 2 - (y i - p i) * (y j - p j)) (by fun_prop)) :=
        Finset.sum_congr rfl fun i _ => hrow i
    _ = R.ρ (∑ i : Fin d, ∑ j : Fin d, (u i * u j) • cmap (fun y => (if i = j then 1 else 0) *
          ∑ k : Fin d, (y k - p k) ^ 2 - (y i - p i) * (y j - p j)) (by fun_prop)) :=
        (map_sum R.ρ _ _).symm
    _ = _ := by
        congr 1
        ext y
        rw [cmap_apply, ← ContMDiffMap.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans (inertiaTensorAbout_quad_integrand p y u)
        rw [ContMDiffMap.coeFnAddMonoidHom_apply, ← ContMDiffMap.coeFnAddMonoidHom_apply,
          map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ContMDiffMap.coe_smul, cmap_apply, smul_eq_mul]

/-- When the mass distribution `ρ` is nonnegative on nonnegative smooth functions, the inertia
tensor about any point is positive semidefinite. -/
lemma dotProduct_inertiaTensorAbout_mulVec_nonneg {d : ℕ} (R : RigidBody d)
    (hρ : ∀ f : C^⊤⟮𝓘(ℝ, Space d), Space d; 𝓘(ℝ, ℝ), ℝ⟯, (∀ x, 0 ≤ f x) → 0 ≤ R.ρ f)
    (p : Space d) (u : Fin d → ℝ) :
    0 ≤ u ⬝ᵥ (R.inertiaTensorAbout p).mulVec u := by
  rw [R.dotProduct_inertiaTensorAbout_mulVec]
  apply hρ
  intro x
  simp only [cmap_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin d => x k - p k) u
  linarith

private lemma parseval_fin3 (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (v : Fin 3 → ℝ) :
    ∑ k : Fin 3, v k ^ 2 =
      (∑ k : Fin 3, v k * (e a).ofLp k) ^ 2 +
      (∑ k : Fin 3, v k * (e b).ofLp k) ^ 2 +
      (∑ k : Fin 3, v k * (e c).ofLp k) ^ 2 := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hsum := e.sum_sq_inner_right w
  have hnorm : ‖w‖ ^ 2 = ∑ k : Fin 3, v k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [w]
  have hinner (i : Fin 3) : inner ℝ (e i) w = ∑ k : Fin 3, v k * (e i).ofLp k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, w]
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    ext x
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all
  rw [← hnorm, ← hsum]
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [hinner]
    ring
  · simp [hbc]
  · simp [hab, hca.symm]

private lemma unit_sum_sq (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    ∑ k : Fin 3, (e i).ofLp k ^ 2 = 1 := by
  have h1 : ‖e i‖ ^ 2 = 1 := by rw [e.orthonormal.1 i]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa using h1

/-- For a three-dimensional rigid body with a nonnegative mass distribution, the moment of inertia
about any axis of an orthonormal frame cannot exceed the sum of the moments about the other two
axes. -/
lemma momentOfInertiaAbout_le_add_of_nonneg (R : RigidBody 3)
    (hρ : ∀ f : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯, (∀ x, 0 ≤ f x) → 0 ≤ R.ρ f)
    (p : Space 3) (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (e a).ofLp ⬝ᵥ (R.inertiaTensorAbout p).mulVec (e a).ofLp ≤
      (e b).ofLp ⬝ᵥ (R.inertiaTensorAbout p).mulVec (e b).ofLp +
      (e c).ofLp ⬝ᵥ (R.inertiaTensorAbout p).mulVec (e c).ofLp := by
  have hdiff :
      (e b).ofLp ⬝ᵥ (R.inertiaTensorAbout p).mulVec (e b).ofLp +
      (e c).ofLp ⬝ᵥ (R.inertiaTensorAbout p).mulVec (e c).ofLp -
      (e a).ofLp ⬝ᵥ (R.inertiaTensorAbout p).mulVec (e a).ofLp =
      R.ρ (cmap (fun y => 2 * (∑ k : Fin 3, (y k - p k) * (e a).ofLp k) ^ 2) (by fun_prop)) := by
    simp only [R.dotProduct_inertiaTensorAbout_mulVec, ← map_add, ← map_sub]
    congr 1
    ext y
    simp only [cmap_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply,
      unit_sum_sq e a, unit_sum_sq e b, unit_sum_sq e c, mul_one]
    have hp := parseval_fin3 e a b c hab hbc hca (fun k => y k - p k)
    linarith
  have hnn :
      0 ≤ R.ρ (cmap (fun y => 2 * (∑ k : Fin 3, (y k - p k) * (e a).ofLp k) ^ 2) (by fun_prop)) :=
    hρ _ fun _ => by simp only [cmap_apply]; positivity
  linarith

/-- Each eigenvalue of `R.inertiaTensorAbout p` equals the quadratic form of the inertia tensor
evaluated on the corresponding unit eigenvector. -/
lemma eigenvalues_inertiaTensorAbout_eq_quadratic {d : ℕ} (R : RigidBody d) (p : Space d)
    (i : Fin d) :
    (R.inertiaTensorAbout_isHermitian p).eigenvalues i =
      ((R.inertiaTensorAbout_isHermitian p).eigenvectorBasis i).ofLp ⬝ᵥ
        (R.inertiaTensorAbout p).mulVec
          ((R.inertiaTensorAbout_isHermitian p).eigenvectorBasis i).ofLp := by
  set hA := R.inertiaTensorAbout_isHermitian p
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
  have hdot : (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
    have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, pow_two] using h1
  rw [hdot, mul_one]

/-- When the mass distribution `ρ` is nonnegative on nonnegative smooth functions, every principal
moment of inertia about any point is nonnegative. -/
lemma principalMoments_nonneg {d : ℕ} (R : RigidBody d)
    (hρ : ∀ f : C^⊤⟮𝓘(ℝ, Space d), Space d; 𝓘(ℝ, ℝ), ℝ⟯, (∀ x, 0 ≤ f x) → 0 ≤ R.ρ f)
    (p : Space d) (i : Fin d) :
    0 ≤ (R.inertiaTensorAbout_isHermitian p).eigenvalues i := by
  rw [R.eigenvalues_inertiaTensorAbout_eq_quadratic]
  exact R.dotProduct_inertiaTensorAbout_mulVec_nonneg hρ p _

/-- Triangle inequality for principal moments of inertia: for a three-dimensional rigid body whose
mass distribution `ρ` is nonnegative on nonnegative smooth functions, no principal moment of inertia
about any point `p` can exceed the sum of the other two. -/
lemma principalMoments_le_add (R : RigidBody 3)
    (hρ : ∀ f : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯, (∀ x, 0 ≤ f x) → 0 ≤ R.ρ f)
    (p : Space 3) (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (R.inertiaTensorAbout_isHermitian p).eigenvalues a ≤
      (R.inertiaTensorAbout_isHermitian p).eigenvalues b +
      (R.inertiaTensorAbout_isHermitian p).eigenvalues c := by
  simp only [R.eigenvalues_inertiaTensorAbout_eq_quadratic]
  exact R.momentOfInertiaAbout_le_add_of_nonneg hρ p
    (R.inertiaTensorAbout_isHermitian p).eigenvectorBasis a b c hab hbc hca

/-- A signed three-dimensional rigid body with mass distribution `ρ(f) = 2 f(0) - f(e₀)`. It has
total mass `1` and diagonal inertia tensors `diag(0, -1, -1)` about the origin and
`diag(0, -2, -2)` about its centre of mass `-e₀`, demonstrating that the principal-moments triangle
inequality fails without a positivity assumption on `ρ`. -/
noncomputable def signedCounterexampleBody : RigidBody 3 where
  ρ :=
    { toFun := fun f => 2 * f 0 - f (Space.basis 0)
      map_add' := fun f g => by simp; ring
      map_smul' := fun c f => by simp; ring }

lemma signedCounterexampleBody_mass : signedCounterexampleBody.mass = 1 := by
  change 2 * (1 : ℝ) - 1 = 1
  norm_num

lemma signedCounterexampleBody_centerOfMass :
    signedCounterexampleBody.centerOfMass = -Space.basis 0 := by
  ext i
  change (1 / signedCounterexampleBody.mass) •
    (2 * (0 : Space 3) i - (Space.basis 0 : Space 3) i) = -(Space.basis 0 : Space 3) i
  rw [signedCounterexampleBody_mass]
  simp

lemma signedCounterexampleBody_inertiaTensor :
    signedCounterexampleBody.inertiaTensor = Matrix.diagonal ![0, -1, -1] := by
  ext i j
  change 2 * ((if i = j then (1 : ℝ) else 0) * ∑ k : Fin 3, ((0 : Space 3) k) ^ 2 -
      (0 : Space 3) i * (0 : Space 3) j) -
    ((if i = j then (1 : ℝ) else 0) * ∑ k : Fin 3, ((Space.basis 0 : Space 3) k) ^ 2 -
      (Space.basis 0 : Space 3) i * (Space.basis 0 : Space 3) j) =
    Matrix.diagonal ![0, -1, -1] i j
  fin_cases i <;> fin_cases j <;> simp [Space.basis_apply]

lemma signedCounterexampleBody_inertiaTensorAbout_centerOfMass :
    signedCounterexampleBody.inertiaTensorAbout signedCounterexampleBody.centerOfMass =
      Matrix.diagonal ![0, -2, -2] := by
  rw [signedCounterexampleBody_centerOfMass]
  ext i j
  change 2 * ((if i = j then (1 : ℝ) else 0) *
      ∑ k : Fin 3, ((0 : Space 3) k - (-Space.basis 0 : Space 3) k) ^ 2 -
      ((0 : Space 3) i - (-Space.basis 0 : Space 3) i) *
      ((0 : Space 3) j - (-Space.basis 0 : Space 3) j)) -
    ((if i = j then (1 : ℝ) else 0) *
      ∑ k : Fin 3, ((Space.basis 0 : Space 3) k - (-Space.basis 0 : Space 3) k) ^ 2 -
      ((Space.basis 0 : Space 3) i - (-Space.basis 0 : Space 3) i) *
      ((Space.basis 0 : Space 3) j - (-Space.basis 0 : Space 3) j)) =
    Matrix.diagonal ![0, -2, -2] i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Space.basis_apply] <;> norm_num

/-- Without a positivity hypothesis on `RigidBody.ρ`, the principal-moments triangle inequality
fails even for a unit-mass rigid body, both about the origin and about its centre of mass. -/
lemma exists_rigidBody_violating_principalMoments_bound :
    ∃ R : RigidBody 3, R.mass = 1 ∧
      R.inertiaTensor = Matrix.diagonal ![0, -1, -1] ∧
      ¬ (R.inertiaTensor 0 0 ≤ R.inertiaTensor 1 1 + R.inertiaTensor 2 2) ∧
      R.inertiaTensorAbout R.centerOfMass = Matrix.diagonal ![0, -2, -2] ∧
      ¬ (R.inertiaTensorAbout R.centerOfMass 0 0 ≤
          R.inertiaTensorAbout R.centerOfMass 1 1 +
          R.inertiaTensorAbout R.centerOfMass 2 2) := by
  refine ⟨signedCounterexampleBody, signedCounterexampleBody_mass,
    signedCounterexampleBody_inertiaTensor, ?_,
    signedCounterexampleBody_inertiaTensorAbout_centerOfMass, ?_⟩
  · rw [signedCounterexampleBody_inertiaTensor]
    norm_num
  · rw [signedCounterexampleBody_inertiaTensorAbout_centerOfMass]
    norm_num

/-- One can describe the motion of rigid body with a fixed (inertial) coordinate system (X,Y,Z)
    and a moving system (x₁,x₂,x₃) rigidly attached to the body. -/
informal_definition coordinate_system where
  tag := "LL31.3"
  deps := [``RigidBody]

/-- A rigid body in three-dimensional space has six degrees of freedom:
    three translational (for the position of its centre of mass) and three
    rotational (for its orientation). -/
informal_lemma rigid_body_dof where
  tag := "LL32-6DF"
  deps := [``RigidBody]

/-- The velocity v of any point in a rigid body is
    v = V + Ω × r,
    where V is the velocity of the origin of the moving system and Ω is the angular velocity. -/
informal_lemma velocity_decomposition where
  tag := "LL31.L3"
  deps := [``RigidBody]

/-- The angular velocity of rotation of a rigid body from a system of coordinates fixed in the
    body is independent of the system chosen. -/
informal_lemma angular_velocity_is_well_defined where
  tag := "LL32-AM"
  deps := [``RigidBody]

/-- The motion of a rigid body can be decomposed into a translation of some reference point plus a
    rotation about that point. There exists a time-dependent vector V(t) and angular velocity ω(t)
    such that v(r) = V + ω × r, where r is measured from the reference point. -/
informal_lemma decomposition_of_motion where
  tag := "LL32-DM"
  deps := [``RigidBody]

/-- The centre of mass of a rigid body moves as if all mass were concentrated at that
    point and acted upon by the resultant external force: M a_CM = ∑ F_ext. -/
informal_lemma center_of_mass_point_moves_as_particle where
  tag := "LL32-CM"
  deps := [``RigidBody]

/-- The total angular momentum about a point O is L = ∫ r × v dm. With v = V + ω × r about the
    centre of mass, L = R × (M V) + I_CM ω, where R is the centre of mass position. -/
informal_lemma angular_momentum_about_point where
  tag := "LL32-L"
  deps := [``RigidBody]

/-- In the inertial frame, the translational equation of motion of a rigid body is given by
    dP/dt = F, where `P` is the total linear momentum and `F` is the total external force acting
    on the body. -/
informal_lemma translational_equation_inertial where
  tag := "LL32-TR"
  deps := [``RigidBody]

/-- In the inertial frame, the rotational equation of motion of a rigid body about the center of
    mass is given by dM/dt = K, where `M` is the total angular momentum and `K` is the total
    external torque. -/
informal_lemma rotational_equation_inertial where
  tag := "LL32-ROT"
  deps := [``RigidBody]

/-- The kinetic energy decomposes into translational and rotational parts:
    T = (1/2) M |V|² + (1/2) ω ⋅ I_CM ω.
    Here V is the velocity of the centre of mass and I_CM is the inertia tensor about that point. -/
informal_lemma kinetic_energy_decomposition where
  tag := "LL32-TK"
  deps := [``RigidBody]

/-- Because the inertia tensor is real symmetric, there exists an orthonormal basis of principal
    axes in which it is diagonal. The corresponding directions are the principal axes of inertia. -/
informal_definition principal_axes_of_inertia where
  tag := "LL32-PAE"
  deps := [``RigidBody]

/-- An asymmetrical top is when none of the principal moments of inertia are equal. -/
informal_definition asymmetrical_top where
  tag := "LL32-AST"
  deps := [``RigidBody]

/-- A symmetrical top is when only two of the principal moments of inertia are equal. -/
informal_definition symmetrical_top where
  tag := "LL32-ST"
  deps := [``RigidBody]

/-- A spherical top is when all three of the principal moments of inertia are equal. -/
informal_definition spherical_top where
  tag := "LL32-SPT"
  deps := [``RigidBody]

/-- A rotating body-fixed frame is a coordinate system attached to the body
    that rotates with the body relative to an inertial (fixed) frame. The frame
    is characterised by its angular velocity vector Ω(t). -/
informal_definition RotatingFrame where
  tag := "LL32-RF"
  deps := [``RigidBody]

/-- The time derivative in the rotating frame, d'/dt, is the derivative
    of the components of a vector with respect to time when expressed in the
    rotating (body-fixed) frame. -/
informal_definition rotating_frame_derivative where
  tag := "LL32-dprime"
  deps := [``RigidBody]

/-- For any vector field A(t), its inertial-frame time derivative equals the rotating-frame
    derivative plus the contribution from the frame rotation:
      (dA/dt)_inertial = (dA/dt)_rotating + Ω × A.
    Here Ω is the angular velocity of the rotating frame. -/
informal_lemma transport_law_inertial_rotating where
  tag := "LL36-Ltransport"
  deps := [``RigidBody]

/-- For linear momentum, the relation between inertial and rotating derivatives is
      (dP/dt)_inertial = d'P/dt + Ω × P.
    So, d'P/dt + Ω × P = F which is the linear-momentum equation in the rotating frame. -/
informal_lemma transport_law_for_momentum where
  tag := "LL32-transportP"
  deps := [``RigidBody]

/-- For angular momentum, the relation between inertial and rotating derivatives is
      (dM/dt)_inertial = d'M/dt + Ω × M,
    and with the rotational form of Newton's law M_tot = (dM/dt)_inertial this yields
      d'M/dt + Ω × M = K,
    the angular-momentum equation in the rotating frame. -/
informal_lemma transport_law_for_angular_momentum where
  tag := "LL32-transportM"
  deps := [``RigidBody]

/-- When motion is described in body-fixed principal axes (I₁, I₂, I₃ diagonal), the equations of
    rotational motion (Euler’s equations) are:
    I₁ dω₁/dt + (I₃ − I₂) ω₂ ω₃ = M₁, with cyclic permutations.
    M is the external torque about the centre of mass. -/
informal_lemma euler_equations where
  tag := "LL32-EQ"
  deps := [``RigidBody]

/-- A rigid body can perform steady (uniform) rotation about any principal axis if the torque about
    that axis vanishes. Stability depends on the ordering of principal moments. -/
informal_lemma steady_rotation_conditions where
  tag := "LL32-SR"
  deps := [``RigidBody]

/-- Rotations about the largest and smallest principal axes are stable under small perturbations;
    rotation about the intermediate axis is unstable (tennis-racket effect). -/
informal_lemma intermediate_axis_instability where
  tag := "LL32-IAI"
  deps := [``RigidBody]

/-- If a rigid body is confined to planar motion, its dynamics reduce to a two-dimensional problem:
    the inertia reduces to a scalar moment and rotation is described
    by a single angular velocity. -/
informal_lemma reduction_to_two_body where
  tag := "LL32-RTB"
  deps := [``RigidBody]

/-- The power delivered to a rigid body by forces is P = ∑ Fᵢ ⋅ vᵢ = F_tot ⋅ V + M ⋅ ω, where F_tot
    is total force, V the reference point velocity, and M the torque. Translational and rotational
    contributions separate. -/
informal_lemma rigid_body_work_and_power where
  tag := "LL32-WP"
  deps := [``RigidBody]

/-- Small oscillations about a stable equilibrium orientation are governed by linearised equations
    obtained by expanding energy to second order in angular displacements. Normal modes and
    frequencies depend on inertia and restoring torques. -/
informal_lemma small_oscillations_about_equilibrium where
  tag := "LL32-SO"
  deps := [``RigidBody]

end RigidBody
