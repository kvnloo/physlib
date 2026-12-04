/-
Copyright (c) 2026 Harsha Vankayalapati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harsha Vankayalapati
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Physlib.Relativity.SpeedOfLight
public import PhyslibAlpha.Relativity.General.ChronologyRelations
public import PhyslibAlpha.Relativity.General.Curvature
public import PhyslibAlpha.Relativity.General.EnergyConditions
public import PhyslibAlpha.Relativity.General.Godel.ClosedTimelikeCurve
public import PhyslibAlpha.Relativity.General.Godel.Einstein

/-!

# The hypotheses of Hawking's chronology protection theorem

The Cauchy horizon of a partial Cauchy surface, its null generators, the condition that it is
compactly generated, and the weak energy condition, stated as definitions.

## i. Overview

Hawking's chronology protection theorem (Hawking, 1992) says that, if the weak energy condition
holds, the boundary of the region of a spacetime with closed timelike curves cannot be a
compactly generated Cauchy horizon, so that closed timelike curves cannot be created in a
finite region. This file does not state the theorem, since the notions needed to state its
conclusion are not yet available (see the roadmap in the notes of the task that produced this
file). It states its hypotheses, in the coordinate spacetimes `(U, g)` with `U ⊆ ℝ⁴` of
`PhyslibAlpha.Relativity.General.ChronologyRelations`, in the signature `(+,-,-,-)`:

- the chronological future and past `I⁺(S)`, `I⁻(S)` of a set `S`, and achronal sets, as a stand-in
  for partial Cauchy surfaces;
- past-inextendible causal curves, parametrised by an interval `J` which has no least element, with
  `pastEnd J` the filter of parameters tending to the past end of `J`; a curve is past-inextendible
  if it has no limit point in `U` at the past end;
- the future domain of dependence `D⁺(S)`: the points `p` of `U` such that every past-inextendible
  future-directed causal curve through `p` meets `S`;
- the future Cauchy horizon `H⁺(S) = closure D⁺(S) \ I⁻(D⁺(S))`;
- the null generators of a set `H`: past-inextendible, future-directed null geodesics in `H`;
- `IsCompactlyGeneratedOn`: all null generators of `H`, followed into the past, enter and remain in
  a compact subset of `U`;
- `WeakEnergyConditionOn`: the weak energy condition for the effective stress-energy tensor
  `T_{ab} = c⁴ G_{ab} / (8 π G)` defined by Einstein's equations;
- `NullConvergenceConditionOn`: the null convergence condition `Ric(k, k) ≥ 0` for every null `k`,
  shown to follow from the weak energy condition by Einstein's equation
  (`WeakEnergyConditionOn.nullConvergenceConditionOn`), the first rung of the theorem;
- `ChronologyProtectionHypotheses`: these hypotheses bundled together.

We check that the definitions are consistent with the Gödel universe: it has a timelike curve
`p ↦ p + τ` in the future of every point of a circle, so every set of its covering space
containing two points `p` and `p + τ` of the period is not achronal (`godel_not_isAchronalOn`),
and it satisfies the weak energy condition (`weakEnergyConditionOn_godelMetric`), and so it
does not contradict the theorem, as there is no partial Cauchy surface through such a circle.

## ii. Key results

- `chronologicalFutureOfSet`, `chronologicalPastOfSet` : `I⁺(S)` and `I⁻(S)`.
- `IsAchronalOn`, `IsPartialCauchySurfaceOn` : achronal sets, partial Cauchy surfaces.
- `futureDomainOfDependence`, `futureCauchyHorizon` : `D⁺(S)` and `H⁺(S)`.
- `IsNullGeneratorOn`, `IsCompactlyGeneratedOn` : null generators, compact generation.
- `einsteinStressEnergy`, `WeakEnergyConditionOn` : the weak energy condition.
- `NullConvergenceConditionOn` : the null convergence condition `Ric(k, k) ≥ 0`.
- `WeakEnergyConditionOn.nullConvergenceConditionOn` : the weak energy condition implies the null
  convergence condition, by Einstein's equation.
- `ChronologyProtectionHypotheses` : the hypotheses of Hawking's theorem.
- `subset_futureDomainOfDependence` : `S ⊆ D⁺(S)`.
- `IsAchronalOn.notMem_chronologyViolatingSet` : achronal sets avoid the chronology violating set.
- `isCompactlyGeneratedOn_empty` : the empty set is compactly generated.
- `godel_not_isAchronalOn`, `weakEnergyConditionOn_godelMetric` : the Gödel universe.

## iii. Table of contents

- A. Chronological future and past of a set
- B. Domains of dependence and Cauchy horizons
- C. Null generators and compact generation
- D. The weak energy condition
- E. The null convergence condition
- F. The hypotheses of the theorem
- G. The Gödel universe

## iv. References

- S. W. Hawking, *The chronology protection conjecture*, Phys. Rev. D 46, 603 (1992).
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Sections 6.5
  and 6.4.
- K. Gödel, *An example of a new type of cosmological solutions of Einstein's field equations of
  gravitation*, Rev. Mod. Phys. 21, 447 (1949).

-/

@[expose] public section

noncomputable section

namespace GeneralRelativity

open Set Filter Topology

variable {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : (Fin 4 → ℝ) → Fin 4 → ℝ}
  {U S : Set (Fin 4 → ℝ)}

/-!

## A. Chronological future and past of a set

-/

/-- The chronological future `I⁺(S)` of a set: the union of the sets `I⁺(p)` for `p ∈ S`. -/
def chronologicalFutureOfSet (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (U S : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  {q | ∃ p ∈ S, q ∈ chronologicalFuture g X U p}

/-- The chronological past `I⁻(S)` of a set: the points `p` with `q ∈ I⁺(p)` for some `q ∈ S`. -/
def chronologicalPastOfSet (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (U S : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  {p | ∃ q ∈ S, q ∈ chronologicalFuture g X U p}

/-- A set is achronal if no two of its points, including a point and itself, are joined by a
future-directed timelike curve. -/
def IsAchronalOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (U S : Set (Fin 4 → ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, q ∉ chronologicalFuture g X U p

/-- A partial Cauchy surface: an achronal subset of the spacetime. Hawking and Ellis ask in
addition that it is a closed spacelike hypersurface, which is not yet formalised. -/
def IsPartialCauchySurfaceOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (U S : Set (Fin 4 → ℝ)) : Prop :=
  S ⊆ U ∧ IsAchronalOn g X U S

/-- Achronal sets avoid the chronology violating set. -/
lemma IsAchronalOn.notMem_chronologyViolatingSet (h : IsAchronalOn g X U S) {p : Fin 4 → ℝ}
    (hp : p ∈ S) : p ∉ chronologyViolatingSet g X U :=
  h p hp p hp

/-- A set containing two points `p`, `q` with `q ∈ I⁺(p)` is not achronal. -/
lemma not_isAchronalOn_of_mem_chronologicalFuture {p q : Fin 4 → ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (h : q ∈ chronologicalFuture g X U p) : ¬ IsAchronalOn g X U S :=
  fun hS => hS p hp q hq h

/-- A subset of an achronal set is achronal. -/
lemma IsAchronalOn.mono {S' : Set (Fin 4 → ℝ)} (h : IsAchronalOn g X U S) (hS' : S' ⊆ S) :
    IsAchronalOn g X U S' :=
  fun p hp q hq => h p (hS' hp) q (hS' hq)

/-!

## B. Domains of dependence and Cauchy horizons

-/

/-- The filter of parameters tending to the past end of the interval `J`. It is trivial when `J`
has a least element. -/
def pastEnd (J : Set ℝ) : Filter ℝ := ⨅ t ∈ J, 𝓟 (J ∩ Iio t)

/-- A past-inextendible future-directed causal curve in `(U, g)` with time orientation `X`,
parametrised by the interval `J`: it is a future-directed causal curve on every compact
subinterval of `J`, and has no limit point in `U` at the past end of `J`. -/
structure IsPastInextendibleCausalCurveOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (U : Set (Fin 4 → ℝ)) (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ) :
    Prop where
  /-- The parameter set is an interval. -/
  ordConnected : J.OrdConnected
  /-- The curve is future-directed and causal on every compact subinterval of `J`. -/
  causal : ∀ a ∈ J, ∀ b ∈ J, a < b → IsFutureCausalCurveOn g X U γ a b
  /-- The curve has no past endpoint in `U`. -/
  no_endpoint : ¬ ∃ q ∈ U, Tendsto γ (pastEnd J) (𝓝 q)

/-- The future domain of dependence `D⁺(S)`: the points `p` of `U` such that every
past-inextendible future-directed causal curve through `p` meets `S` in the past of `p`. -/
def futureDomainOfDependence (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (U S : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  {p | p ∈ U ∧ ∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ) (t₀ : ℝ),
    IsPastInextendibleCausalCurveOn g X U J γ → t₀ ∈ J → γ t₀ = p → ∃ t ∈ J, t ≤ t₀ ∧ γ t ∈ S}

/-- The future Cauchy horizon `H⁺(S) = closure D⁺(S) \ I⁻(D⁺(S))`, with the closure taken in
`U`. -/
def futureCauchyHorizon (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (U S : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  (closure (futureDomainOfDependence g X U S) ∩ U) \
    chronologicalPastOfSet g X U (futureDomainOfDependence g X U S)

/-- A set `S ⊆ U` lies in its future domain of dependence. -/
lemma subset_futureDomainOfDependence (hS : S ⊆ U) : S ⊆ futureDomainOfDependence g X U S :=
  fun _ hp => ⟨hS hp, fun _ _ t₀ _ ht₀ hγ => ⟨t₀, ht₀, le_rfl, hγ ▸ hp⟩⟩

/-- The future Cauchy horizon lies in `U`. -/
lemma futureCauchyHorizon_subset : futureCauchyHorizon g X U S ⊆ U := fun _ hp => hp.1.2

/-- The future Cauchy horizon is disjoint from the chronological past of `D⁺(S)`. -/
lemma disjoint_futureCauchyHorizon_chronologicalPastOfSet :
    Disjoint (futureCauchyHorizon g X U S)
      (chronologicalPastOfSet g X U (futureDomainOfDependence g X U S)) :=
  Set.disjoint_left.2 fun _ hp => hp.2

/-!

## C. Null generators and compact generation

-/

/-- A null generator of the set `H` in `(U, g)` with time orientation `X`, parametrised by the
open interval `J`: a `C²` future-directed null geodesic `γ` contained in `H`, with non-zero
tangent, which is past-inextendible in `H`. -/
structure IsNullGeneratorOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (H : Set (Fin 4 → ℝ)) (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ) :
    Prop where
  /-- The parameter set is a non-empty open interval. -/
  isOpen : IsOpen J
  /-- The parameter set is an interval. -/
  ordConnected : J.OrdConnected
  /-- The parameter set is non-empty. -/
  nonempty : J.Nonempty
  /-- The curve lies in `H`. -/
  mem : ∀ t ∈ J, γ t ∈ H
  /-- The curve is `C²`. -/
  contDiffAt : ∀ t ∈ J, ContDiffAt ℝ 2 γ t
  /-- The tangent vector is null. -/
  isNull : ∀ t ∈ J, IsNull (Matrix.toBilin' (g (γ t))) (deriv γ t)
  /-- The tangent vector is future-directed. -/
  futureDirected : ∀ t ∈ J, 0 < Matrix.toBilin' (g (γ t)) (X (γ t)) (deriv γ t)
  /-- The geodesic equation `γ''^a + Γ^a_{bc} γ'^b γ'^c = 0`. -/
  geodesic : ∀ t ∈ J, ∀ a, deriv (deriv γ) t a
    + ∑ b, ∑ c, christoffel g (γ t) a b c * deriv γ t b * deriv γ t c = 0
  /-- The curve has no past endpoint in `H`. -/
  no_endpoint : ¬ ∃ q ∈ H, Tendsto γ (pastEnd J) (𝓝 q)

/-- The set `H` is compactly generated in `U`: there is a compact set `K ⊆ U` such that every
null generator of `H`, followed into the past, enters and remains in `K`. -/
def IsCompactlyGeneratedOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : (Fin 4 → ℝ) → Fin 4 → ℝ) (U H : Set (Fin 4 → ℝ)) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ),
    IsNullGeneratorOn g X H J γ → ∀ᶠ t in pastEnd J, γ t ∈ K

/-- The empty set has no null generators, so it is compactly generated. -/
lemma isCompactlyGeneratedOn_empty : IsCompactlyGeneratedOn g X U ∅ :=
  ⟨∅, isCompact_empty, empty_subset _, fun _ _ h =>
    absurd (h.mem _ h.nonempty.choose_spec) (notMem_empty _)⟩

/-!

## D. The weak energy condition

-/

/-- The effective stress-energy tensor `T_{ab} = c⁴ G_{ab} / (8 π G)` defined by Einstein's
equations, as a bilinear form at the point `x`. It includes the contribution of any cosmological
constant.

- `G : ℝ` is Newton's constant.
- `c : SpeedOfLight` is the speed of light; take `c = 1` for units in which it is one. -/
def einsteinStressEnergy (G : ℝ) (c : SpeedOfLight)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (((c : ℝ) ^ 4 / (8 * Real.pi * G)) • Matrix.of (einstein g x))

/-- The weak energy condition on `U`: at every point of `U`, the effective stress-energy tensor
`T_{ab} = c⁴ G_{ab} / (8 π G)` satisfies `T u u ≥ 0` for every timelike vector `u`. -/
def WeakEnergyConditionOn (G : ℝ) (c : SpeedOfLight)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U, WeakEnergyCondition (Matrix.toBilin' (g x)) (einsteinStressEnergy G c g x)

/-!

## E. The null convergence condition

-/

/-- The Einstein tensor contracted with a vector `k` that is `g`-orthogonal to itself (in
particular, a null vector) equals the Ricci tensor contracted with it:
`G_{ab} k^a k^b = R_{ab} k^a k^b`, since `G_{ab} = R_{ab} - g_{ab} R / 2` and `g_{ab} k^a k^b = 0`.
-/
lemma einstein_contract_eq_ricci_contract_of_self_orthogonal
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) {k : Fin 4 → ℝ}
    (hk : Matrix.toBilin' (g x) k k = 0) :
    Matrix.toBilin' (Matrix.of (einstein g x)) k k
      = Matrix.toBilin' (Matrix.of (ricci g x)) k k := by
  have h : Matrix.toBilin' (Matrix.of (einstein g x)) k k
      = Matrix.toBilin' (Matrix.of (ricci g x)) k k
        - ricciScalar g x / 2 * Matrix.toBilin' (g x) k k := by
    simp only [Matrix.toBilin'_apply, Matrix.of_apply, einstein, Fin.sum_univ_four]
    ring
  rw [h, hk]
  ring

/-- The null convergence condition on `U`: at every point of `U`, the Ricci tensor satisfies
`R_{ab} k^a k^b ≥ 0` for every null vector `k`. This is the curvature form of Hawking's
convergence condition for null geodesics. -/
def NullConvergenceConditionOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (U : Set (Fin 4 → ℝ)) :
    Prop :=
  ∀ x ∈ U, ∀ k, IsNull (Matrix.toBilin' (g x)) k → 0 ≤ Matrix.toBilin' (Matrix.of (ricci g x)) k k

/-- The weak energy condition implies the null convergence condition by Einstein's equation:
`Ric(k, k) ≥ 0` for every null `k`. This is the first rung of Hawking's chronology protection
theorem. -/
lemma WeakEnergyConditionOn.nullConvergenceConditionOn {G : ℝ} (hG : 0 < G) (c : SpeedOfLight)
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)}
    (hlor : IsLorentzianMetricOn g U) (h : WeakEnergyConditionOn G c g U) :
    NullConvergenceConditionOn g U := by
  intro x hx k hk
  have hc : 0 < (c : ℝ) := c.val_pos
  have hpos : 0 < (c : ℝ) ^ 4 / (8 * Real.pi * G) := by positivity
  have hT := (h x hx).nullEnergyCondition (hlor.lorentzian x hx) k hk
  simp only [einsteinStressEnergy, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_nonneg_iff_of_pos_left hpos] at hT
  rwa [einstein_contract_eq_ricci_contract_of_self_orthogonal g x hk.1] at hT

/-!

## F. The hypotheses of the theorem

-/

/-- The hypotheses of Hawking's chronology protection theorem for the coordinate spacetime
`(U, g)` with time orientation `X` and partial Cauchy surface `S`: Newton's constant is
positive, the metric is Lorentzian, `X` is a time orientation, `S` is a partial Cauchy surface,
the weak energy condition holds, and the future Cauchy horizon of `S` is non-empty and compactly
generated. -/
structure ChronologyProtectionHypotheses (G : ℝ) (c : SpeedOfLight)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (U S : Set (Fin 4 → ℝ)) : Prop where
  /-- Newton's constant is positive. -/
  newton_pos : 0 < G
  /-- The metric is Lorentzian on `U`. -/
  lorentzian : IsLorentzianMetricOn g U
  /-- The vector field `X` is a time orientation. -/
  timeOrientation : IsTimeOrientationOn g U X
  /-- `S` is a partial Cauchy surface. -/
  partialCauchySurface : IsPartialCauchySurfaceOn g X U S
  /-- The weak energy condition holds. -/
  weakEnergy : WeakEnergyConditionOn G c g U
  /-- The future Cauchy horizon of `S` is non-empty. -/
  horizon_nonempty : (futureCauchyHorizon g X U S).Nonempty
  /-- The future Cauchy horizon of `S` is compactly generated. -/
  compactlyGenerated : IsCompactlyGeneratedOn g X U (futureCauchyHorizon g X U S)

/-!

## G. The Gödel universe

-/

/-- The time orientation `∂_t` of the Gödel universe. -/
def godelTimeOrientation : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ => Pi.single 0 1

/-- The vector field `∂_t` is a time orientation of the Gödel universe. -/
lemma isTimeOrientationOn_godel {a : ℝ} (c : SpeedOfLight) :
    IsTimeOrientationOn (godelMetric a c) godelDomain godelTimeOrientation where
  continuousOn := continuousOn_const
  isTimelike y _ := by
    simp only [IsTimelike, godelTimeOrientation, godelMetric_bilin]
    simp

/-- Beyond the critical radius, the circle around the axis is a future-directed timelike curve
for the time orientation `∂_t`, when it is run in the direction of increasing `φ`. -/
lemma isFutureTimelikeCurveOn_godelCircle {a : ℝ} (ha : 0 < a) (c : SpeedOfLight)
    {t₀ r₀ z₀ : ℝ} (h : godelCriticalRadius < r₀) :
    IsFutureTimelikeCurveOn (godelMetric a c) godelTimeOrientation godelDomain
      (godelCircle t₀ r₀ z₀) 0 (2 * Real.pi) := by
  refine ⟨(isTimelikeLoopMod_godelCircle ha c h).1, fun s hs => ?_⟩
  have hu : UniqueDiffWithinAt ℝ (Icc 0 (2 * Real.pi)) s :=
    uniqueDiffOn_Icc (by positivity) s hs
  rw [(hasDerivAt_godelCircle t₀ r₀ z₀ s).hasDerivWithinAt.derivWithin hu]
  have hr : 0 < Real.sinh r₀ :=
    Real.sinh_pos_iff.2 (godelCriticalRadius_pos.trans h)
  have hc : 0 < (c : ℝ) := c.val_pos
  simp only [godelTimeOrientation, godelMetric_bilin]
  simp [godelCircle]
  positivity

/-- In the Gödel universe, the translate of a point of the circle beyond the critical radius by
the period lies in the chronological future of the point. Modulo the period, the point is in its
own chronological future. -/
lemma godelCircle_add_period_mem_chronologicalFuture {a : ℝ} (ha : 0 < a) (c : SpeedOfLight)
    {t₀ r₀ z₀ : ℝ} (h : godelCriticalRadius < r₀) :
    godelCircle t₀ r₀ z₀ 0 + godelPeriod ∈
      chronologicalFuture (godelMetric a c) godelTimeOrientation godelDomain
        (godelCircle t₀ r₀ z₀ 0) := by
  have hloop := (isTimelikeLoopMod_godelCircle (t₀ := t₀) (z₀ := z₀) ha c h).2
  exact Relation.TransGen.single ⟨godelCircle t₀ r₀ z₀, 0, 2 * Real.pi,
    isFutureTimelikeCurveOn_godelCircle ha c h, rfl, hloop⟩

/-- In the Gödel universe, a set containing a point of the circle beyond the critical radius and
its translate by the period is not achronal, so it is not a partial Cauchy surface. -/
lemma godel_not_isAchronalOn {a : ℝ} (ha : 0 < a) (c : SpeedOfLight) {t₀ r₀ z₀ : ℝ}
    (h : godelCriticalRadius < r₀) (hp : godelCircle t₀ r₀ z₀ 0 ∈ S)
    (hq : godelCircle t₀ r₀ z₀ 0 + godelPeriod ∈ S) :
    ¬ IsAchronalOn (godelMetric a c) godelTimeOrientation godelDomain S :=
  not_isAchronalOn_of_mem_chronologicalFuture hp hq
    (godelCircle_add_period_mem_chronologicalFuture ha c h)

/-- The Einstein tensor of the Gödel universe contracted with a vector `u` is
`Λ g(u, u) + (8 π G / c⁴) ρ g(u, ∂_t)²`. -/
lemma einstein_godel_contract {a G : ℝ} (ha : 0 < a) (hG : G ≠ 0) (c : SpeedOfLight)
    {x : Fin 4 → ℝ} (hx : x ∈ godelDomain) (u : Fin 4 → ℝ) :
    Matrix.toBilin' (Matrix.of (einstein (godelMetric a c) x)) u u
      = godelCosmologicalConstant a * Matrix.toBilin' (godelMetric a c x) u u
        + 8 * Real.pi * G / (c : ℝ) ^ 4 * godelDensity G c a
          * Matrix.toBilin' (godelMetric a c x) u (Pi.single 0 1) ^ 2 := by
  have key := einstein_sub_cosmological_godel ha hG c hx
  simp only [godelVelocityLower] at key
  simp only [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.of_apply, Pi.single_apply]
  have key' : ∀ i j, einstein (godelMetric a c) x i j
      = godelCosmologicalConstant a * godelMetric a c x i j + 8 * Real.pi * G / (c : ℝ) ^ 4
        * godelDensity G c a * godelMetric a c x i 0 * godelMetric a c x j 0 := by
    intro i j
    linarith [key i j]
  simp only [key']
  simp only [Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero, Fin.reduceEq]
  ring

/-- The Gödel universe satisfies the weak energy condition: the effective stress-energy tensor of
the dust and the cosmological constant satisfies `T u u ≥ 0` for timelike `u`. -/
lemma weakEnergyConditionOn_godelMetric {a G : ℝ} (ha : 0 < a) (hG : 0 < G) (c : SpeedOfLight) :
    WeakEnergyConditionOn G c (godelMetric a c) godelDomain := by
  intro x hx u hu
  have hc : 0 < (c : ℝ) := c.val_pos
  have hlor := (isLorentzianMetricOn_godelMetric ha c).lorentzian x hx
  have he0 : Matrix.toBilin' (godelMetric a c x) (Pi.single 0 1) (Pi.single 0 1) = (c : ℝ) ^ 2 := by
    rw [godelMetric_bilin]
    simp
  have hcs := hlor.mul_self_le_sq_of_isTimelike hu (Pi.single 0 1)
  rw [he0] at hcs
  simp only [einsteinStressEnergy, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [einstein_godel_contract ha hG.ne' c hx u]
  set guu := Matrix.toBilin' (godelMetric a c x) u u
  set P := Matrix.toBilin' (godelMetric a c x) u (Pi.single 0 1)
  have hguu : 0 < guu := hu
  have hρ : 0 < godelDensity G c a := by unfold godelDensity; positivity
  have h1 : godelDensity G c a * (guu * (c : ℝ) ^ 2) ≤ godelDensity G c a * P ^ 2 :=
    mul_le_mul_of_nonneg_left hcs hρ.le
  have h2 : (c : ℝ) ^ 4 / (8 * Real.pi * G) * (godelCosmologicalConstant a * guu)
      + godelDensity G c a * (guu * (c : ℝ) ^ 2)
      = guu * ((c : ℝ) ^ 4 / (16 * Real.pi * G * a ^ 2)) := by
    have hπ := Real.pi_ne_zero
    have : a ≠ 0 := ha.ne'
    simp only [godelCosmologicalConstant, godelDensity]
    field_simp
    ring
  have h3 : 0 ≤ guu * ((c : ℝ) ^ 4 / (16 * Real.pi * G * a ^ 2)) := by positivity
  have h4 : (c : ℝ) ^ 4 / (8 * Real.pi * G) * (8 * Real.pi * G / (c : ℝ) ^ 4) = 1 := by
    have hπ := Real.pi_ne_zero
    field_simp
  calc (0 : ℝ) ≤ (c : ℝ) ^ 4 / (8 * Real.pi * G) * (godelCosmologicalConstant a * guu)
      + godelDensity G c a * P ^ 2 := by linarith
    _ = _ := by
      have : (c : ℝ) ^ 4 / (8 * Real.pi * G)
          * (8 * Real.pi * G / (c : ℝ) ^ 4 * godelDensity G c a * P ^ 2)
            = godelDensity G c a * P ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, h4, one_mul]
      rw [mul_add, this]

end GeneralRelativity
