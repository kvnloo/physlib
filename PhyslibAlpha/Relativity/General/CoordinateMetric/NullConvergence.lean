/-
Copyright (c) 2026 Kevin Rajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Rajan
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein

/-!

# Null convergence of a coordinate metric

Einstein's equation turns the null energy condition into null convergence.

## i. Overview

In a null direction `k`, the metric term in the Einstein tensor vanishes, so `Ric(k,k) = G(k,k)`.
If `G = κ T` with `κ > 0`, nonnegative stress-energy in that direction gives nonnegative Ricci
curvature in the same direction.

## ii. Key results

- `CoordinateMetric.ricciComp_null_contraction_nonneg` : null convergence from Einstein's
  equation and the null energy condition.

## iii. Table of contents

- A. Null convergence

## iv. References

See the references in `PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein`.
-/

public section

namespace GeneralRelativity.CoordinateMetric

/-!

## A. Null convergence

-/

/-- At a point satisfying Einstein's equation with positive coupling, nonnegative stress-energy
in a null direction implies nonnegative Ricci curvature in that direction. -/
lemma ricciComp_null_contraction_nonneg {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (k : Fin 1 ⊕ Fin d → ℝ) (T : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hEinstein : ∀ i j, C.einsteinComp x i j = κ * T i j)
    (hnull : (∑ i, ∑ j, C.gComp x i j * k i * k j) = 0)
    (hT : 0 ≤ ∑ i, ∑ j, k i * k j * T i j) :
    0 ≤ ∑ i, ∑ j, k i * k j * C.ricciComp x i j := by
  rw [← C.einsteinComp_null_contraction x k hnull]
  calc
    0 ≤ κ * (∑ i, ∑ j, k i * k j * T i j) := mul_nonneg hκ.le hT
    _ = ∑ i, ∑ j, k i * k j * C.einsteinComp x i j := by
      simp only [Finset.mul_sum, hEinstein]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end GeneralRelativity.CoordinateMetric
