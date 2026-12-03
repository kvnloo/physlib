/-
Copyright (c) 2026 Kevin Rajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Rajan
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The linear reservoir: positivity, mass balance, and explicit-Euler stability

## i. Overview

A linear reservoir stores a quantity `S` (storage, e.g. water volume per unit catchment area)
that is fed at a constant rate `P` (input flux) and drains at a rate proportional to the
storage, `S / k`, where `k` is the residence time:

`dS/dt = P - S / k`.

Units: `S` has the dimension of a storage `[S]`, `P` of `[S] / [T]`, `k` and `t` of `[T]`.
All statements below are in a fixed unit system, with `S P k t` real numbers.

Every hypothesis carries its weight. For each one, the file contains a counterexample
at a point just outside the hypothesis (`Adverse examples`).

## ii. Key results

- `LinearReservoir.solution` : the closed form `k P + (S₀ - k P) exp (-t / k)`.
- `LinearReservoir.solution_unique` : the closed form is the only solution of the ODE.
- `LinearReservoir.solution_nonneg` : `S₀ ≥ 0`, `P ≥ 0`, `k > 0` imply `S t ≥ 0` for `t ≥ 0`.
- `LinearReservoir.mass_balance` : `S t = S₀ + P t - (∫ s in 0..t, S s) / k`.
- `LinearReservoir.euler_nonneg` : explicit Euler keeps `S ≥ 0` for `0 ≤ dt ≤ k`.
- `LinearReservoir.euler_tendsto_iff` : explicit Euler converges to the equilibrium `k P` for
  every initial storage exactly when `dt < 2 k`.
- `LinearReservoir.euler_mass_balance` : the discrete mass balance holds exactly.

## iii. Table of contents

- A. Continuous time: closed form, uniqueness, positivity, mass balance
- B. Explicit Euler: closed form, positivity, mass balance, stability
- C. Adverse examples

## iv. References

- Dooge, J. C. I. (1973). Linear theory of hydrologic systems. USDA Technical Bulletin 1468.

-/

@[expose] public section

namespace LinearReservoir

open Filter Topology

/-!

## A. Continuous time

-/

/-- The closed-form storage of a linear reservoir with residence time `k`, constant input
  flux `P` and initial storage `S₀`. -/
noncomputable def solution (k P S₀ t : ℝ) : ℝ :=
  k * P + (S₀ - k * P) * Real.exp (-t / k)

lemma solution_zero (k P S₀ : ℝ) : solution k P S₀ 0 = S₀ := by
  simp [solution]

/-- The closed form solves `dS/dt = P - S / k`. -/
lemma solution_hasDerivAt {k : ℝ} (hk : k ≠ 0) (P S₀ t : ℝ) :
    HasDerivAt (solution k P S₀) (P - solution k P S₀ t / k) t := by
  have h1 : HasDerivAt (fun t : ℝ => -t / k) (-1 / k) t := by
    simpa [neg_div] using (hasDerivAt_id t).neg.div_const k
  have h2 := ((h1.exp).const_mul (S₀ - k * P)).const_add (k * P)
  show HasDerivAt (fun t : ℝ => k * P + (S₀ - k * P) * Real.exp (-t / k)) _ t
  refine h2.congr_deriv ?_
  simp only [solution]
  field_simp
  ring

/-- Uniqueness: every differentiable solution of `dS/dt = P - S / k` with `S 0 = S₀` is the
  closed form. -/
lemma solution_unique {k : ℝ} (hk : k ≠ 0) {P S₀ : ℝ} {S : ℝ → ℝ}
    (hS : ∀ t, HasDerivAt S (P - S t / k) t) (h0 : S 0 = S₀) :
    S = solution k P S₀ := by
  -- `g t = (S t - k P) exp (t / k)` has zero derivative.
  set g : ℝ → ℝ := fun t => (S t - k * P) * Real.exp (t / k) with hg
  have hgd : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t / k) (1 / k) t := by
      simpa using (hasDerivAt_id t).div_const k
    have h2 := ((hS t).sub_const (k * P)).mul h1.exp
    convert h2 using 1
    field_simp
    ring
  have hconst : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun x => (hgd x).differentiableAt) (fun x => (hgd x).deriv) t 0
  funext t
  have ht := hconst t
  simp only [hg, h0] at ht
  rw [zero_div, Real.exp_zero, mul_one] at ht
  have hne : Real.exp (t / k) ≠ 0 := (Real.exp_pos _).ne'
  have hinv : Real.exp (-t / k) = (Real.exp (t / k))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have : S t - k * P = (S₀ - k * P) * Real.exp (-t / k) := by
    rw [hinv, ← div_eq_mul_inv, eq_div_iff hne]
    exact ht
  simp only [solution]
  linarith

/-- Positivity. With a nonnegative initial storage, a nonnegative input flux and a positive
  residence time, the storage stays nonnegative. -/
lemma solution_nonneg {k P S₀ : ℝ} (hk : 0 < k) (hP : 0 ≤ P) (hS₀ : 0 ≤ S₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ solution k P S₀ t := by
  have hexp : Real.exp (-t / k) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
  have hpos : 0 < Real.exp (-t / k) := Real.exp_pos _
  simp only [solution]
  nlinarith [mul_nonneg hk.le hP, mul_nonneg hS₀ hpos.le, mul_nonneg (mul_nonneg hk.le hP) (sub_nonneg.2 hexp)]

/-- Strict positivity for a strictly positive initial storage. -/
lemma solution_pos {k P S₀ : ℝ} (hk : 0 < k) (hP : 0 ≤ P) (hS₀ : 0 < S₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 < solution k P S₀ t := by
  have hexp : Real.exp (-t / k) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
  have hpos : 0 < Real.exp (-t / k) := Real.exp_pos _
  simp only [solution]
  nlinarith [mul_nonneg hk.le hP, mul_pos hS₀ hpos, mul_nonneg (mul_nonneg hk.le hP) (sub_nonneg.2 hexp)]

/-- Boundedness: the storage never leaves the interval between `S₀` and the equilibrium `k P`. -/
lemma solution_le_max {k P S₀ : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    solution k P S₀ t ≤ max S₀ (k * P) := by
  have hexp : Real.exp (-t / k) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
  have hpos : 0 < Real.exp (-t / k) := Real.exp_pos _
  simp only [solution]
  rcases le_total S₀ (k * P) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- Mass balance. The stored quantity is the initial storage, plus the integrated input, minus
  the integrated outflow `S / k`. This holds for every solution, with no sign hypotheses. -/
lemma mass_balance {k : ℝ} {P : ℝ} {S : ℝ → ℝ}
    (hS : ∀ t, HasDerivAt S (P - S t / k) t) (t : ℝ) :
    S t = S 0 + P * t - (∫ s in (0 : ℝ)..t, S s) / k := by
  have hc : Continuous S := continuous_iff_continuousAt.2 fun x => (hS x).continuousAt
  have hint : ∫ s in (0 : ℝ)..t, (P - S s / k) = S t - S 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hS x)
      ((continuous_const.sub (hc.div_const k)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.div_const k |>.intervalIntegrable _ _),
    intervalIntegral.integral_div] at hint
  simp at hint
  linarith

/-- The storage converges to the equilibrium `k P` as `t → ∞`. -/
lemma solution_tendsto {k : ℝ} (hk : 0 < k) (P S₀ : ℝ) :
    Tendsto (solution k P S₀) atTop (𝓝 (k * P)) := by
  have h0 : Tendsto (fun t : ℝ => t / k) atTop atTop := tendsto_id.atTop_div_const hk
  have h1 : Tendsto (fun t : ℝ => -t / k) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp h0).congr fun t => ?_
    simp [neg_div]
  have h := Real.tendsto_exp_atBot.comp h1
  have h3 := (h.const_mul (S₀ - k * P)).const_add (k * P)
  rw [mul_zero, add_zero] at h3
  exact h3

/-!

## B. Explicit Euler

-/

/-- One explicit-Euler step of size `dt`: `S + dt (P - S / k)`. -/
noncomputable def eulerStep (k P dt S : ℝ) : ℝ := S + dt * (P - S / k)

/-- The explicit-Euler iterates from `S₀`. -/
noncomputable def euler (k P dt S₀ : ℝ) : ℕ → ℝ
  | 0 => S₀
  | n + 1 => eulerStep k P dt (euler k P dt S₀ n)

lemma eulerStep_eq (k P dt S : ℝ) :
    eulerStep k P dt S = (1 - dt / k) * S + dt * P := by
  simp only [eulerStep]; ring

/-- The iterates in closed form: a geometric relaxation to `k P` with ratio `1 - dt / k`. -/
lemma euler_eq {k : ℝ} (hk : k ≠ 0) (P dt S₀ : ℝ) (n : ℕ) :
    euler k P dt S₀ n = k * P + (1 - dt / k) ^ n * (S₀ - k * P) := by
  induction n with
  | zero => simp [euler]
  | succ n ih =>
    rw [euler, ih, eulerStep_eq, pow_succ]
    field_simp
    ring

/-- Euler positivity (one step). With `0 ≤ dt ≤ k`, a nonnegative storage and input give a
  nonnegative storage. -/
lemma eulerStep_nonneg {k P dt S : ℝ} (hk : 0 < k) (hdt : dt ≤ k) (hdt0 : 0 ≤ dt)
    (hP : 0 ≤ P) (hS : 0 ≤ S) : 0 ≤ eulerStep k P dt S := by
  rw [eulerStep_eq]
  have : 0 ≤ 1 - dt / k := by
    rw [sub_nonneg, div_le_one hk]; exact hdt
  positivity

/-- Euler positivity: for all steps. -/
lemma euler_nonneg {k P dt S₀ : ℝ} (hk : 0 < k) (hdt : dt ≤ k) (hdt0 : 0 ≤ dt)
    (hP : 0 ≤ P) (hS₀ : 0 ≤ S₀) (n : ℕ) : 0 ≤ euler k P dt S₀ n := by
  induction n with
  | zero => simpa [euler] using hS₀
  | succ n ih => exact eulerStep_nonneg hk hdt hdt0 hP ih

/-- Discrete mass balance, exact for every step size: the storage after `n` steps is the
  initial storage plus the input over `n * dt`, minus the outflow accumulated per step. -/
lemma euler_mass_balance (k P dt S₀ : ℝ) (n : ℕ) :
    euler k P dt S₀ n =
      S₀ + n * dt * P - dt * (∑ i ∈ Finset.range n, euler k P dt S₀ i / k) := by
  induction n with
  | zero => simp [euler]
  | succ n ih =>
    rw [Finset.sum_range_succ, euler, eulerStep]
    push_cast
    linear_combination ih

/-- The equilibrium is a fixed point of explicit Euler for every step size. -/
lemma euler_equilibrium {k : ℝ} (hk : k ≠ 0) (P dt : ℝ) (n : ℕ) :
    euler k P dt (k * P) n = k * P := by
  rw [euler_eq hk]; simp

/-- The geometric ratio has absolute value below one exactly when `0 < dt < 2 k`. -/
lemma abs_ratio_lt_one_iff {k dt : ℝ} (hk : 0 < k) :
    |1 - dt / k| < 1 ↔ 0 < dt ∧ dt < 2 * k := by
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have a : 0 < dt / k := by linarith
    have b : dt / k < 2 := by linarith
    exact ⟨(div_pos_iff_of_pos_right hk).1 a, (div_lt_iff₀ hk).1 b⟩
  · rintro ⟨h1, h2⟩
    have b : dt / k < 2 := (div_lt_iff₀ hk).2 h2
    have a : 0 < dt / k := div_pos h1 hk
    constructor <;> linarith

/-- Euler stability. For `0 < dt < 2 k`, the iterates converge to the equilibrium `k P` for
  every initial storage. -/
lemma euler_tendsto {k P dt : ℝ} (hk : 0 < k) (hdt : 0 < dt) (h2 : dt < 2 * k) (S₀ : ℝ) :
    Tendsto (euler k P dt S₀) atTop (𝓝 (k * P)) := by
  have hr : |1 - dt / k| < 1 := (abs_ratio_lt_one_iff hk).2 ⟨hdt, h2⟩
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (S₀ - k * P)
  simp only [zero_mul] at this
  have h := this.const_add (k * P)
  simp only [add_zero] at h
  exact h.congr fun n => (euler_eq hk.ne' P dt S₀ n).symm

/-- The Euler error contracts by the factor `|1 - dt / k|` at every step. -/
lemma euler_error_le {k P dt S₀ : ℝ} (hk : 0 < k) (n : ℕ) :
    |euler k P dt S₀ n - k * P| = |1 - dt / k| ^ n * |S₀ - k * P| := by
  rw [euler_eq hk.ne']
  simp [abs_mul, abs_pow]

/-- If the iterates from the initial storage `k P + 1` converge to `k P`, then the ratio
  `1 - dt / k` has absolute value below one. -/
lemma abs_ratio_lt_one_of_tendsto {k P dt : ℝ} (hk : 0 < k)
    (h : Tendsto (euler k P dt (k * P + 1)) atTop (𝓝 (k * P))) : |1 - dt / k| < 1 := by
  have h1 := h.sub_const (k * P)
  rw [sub_self] at h1
  have h2 : Tendsto (fun n : ℕ => (1 - dt / k) ^ n) atTop (𝓝 0) := by
    refine h1.congr fun n => ?_
    rw [euler_eq hk.ne']; ring
  exact tendsto_pow_atTop_nhds_zero_iff.1 h2

/-- Euler stability is sharp: the step bound `dt < 2 k` is necessary and sufficient for the
  iterates to converge to the equilibrium from every initial storage. -/
lemma euler_tendsto_iff {k P dt : ℝ} (hk : 0 < k) (hdt : 0 < dt) :
    (∀ S₀ : ℝ, Tendsto (euler k P dt S₀) atTop (𝓝 (k * P))) ↔ dt < 2 * k := by
  constructor
  · intro h
    exact ((abs_ratio_lt_one_iff hk).1 (abs_ratio_lt_one_of_tendsto hk (h (k * P + 1)))).2
  · exact fun h S₀ => euler_tendsto hk hdt h S₀

/-!

## C. Adverse examples

Each example sits just outside one hypothesis of a lemma above, and the conclusion fails.
All use `k = 1`.

-/

/-- Positivity needs `0 ≤ P`. With `S₀ = 0`, `P = -1`, `t = 1`, the storage is negative. -/
example : solution 1 (-1) 0 1 < 0 := by
  have h : Real.exp (-1 / 1) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
  rw [Real.exp_zero] at h
  simp only [solution]
  nlinarith

/-- Positivity needs `0 ≤ S₀`. With `S₀ = -1`, `P = 0`, the storage is negative for all `t`. -/
example (t : ℝ) : solution 1 0 (-1) t < 0 := by
  have := Real.exp_pos (-t / 1)
  simp only [solution]
  nlinarith

/-- Convergence needs `0 < k`. With `k = -1`, `S₀ = 1`, `P = 0` the closed form is `exp t`.
  It does not converge to the equilibrium `k P = 0`. -/
example : ¬ Tendsto (solution (-1) 0 1) atTop (𝓝 ((-1) * 0)) := by
  have h : solution (-1) 0 1 = Real.exp := by
    funext t; simp [solution]
  rw [h]
  intro hh
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_exp_atTop _ hh

/-- Mass balance needs the loss term. Dropping `- (∫ S) / k`, with `S₀ = 0`, `P = 1`, `k = 1`,
  fails at `t = 1`, where the storage is `1 - exp (-1) ≠ 1`. -/
example : solution 1 1 0 1 ≠ 0 + 1 * 1 := by
  have := Real.exp_pos (-1 / 1)
  intro h
  simp only [solution] at h
  nlinarith

/-- Euler positivity needs `dt ≤ k`. With `k = 1`, `dt = 3 / 2`, `P = 0`, `S₀ = 1`, one step
  gives `-1 / 2 < 0`, although `dt < 2 k` holds and the scheme is stable. -/
example : eulerStep 1 0 (3 / 2) 1 < 0 := by
  norm_num [eulerStep]

/-- Euler stability needs `dt < 2 k`. At `dt = 2 k` the iterates oscillate forever: from
  `S₀ = k P + 1` they alternate between `P - 1` and `P + 1` (here `k = 1`). -/
example (P : ℝ) : euler 1 P 2 (P + 1) 1 = P - 1 ∧ euler 1 P 2 (P + 1) 2 = P + 1 := by
  constructor <;> (rw [euler_eq one_ne_zero]; ring)

/-- Euler stability needs `dt < 2 k`. Just above, at `dt = 5 / 2 > 2 = 2 k`, the iterates
  do not converge to equilibrium. -/
example (P : ℝ) : ¬ Tendsto (euler 1 P (5 / 2) (1 * P + 1)) atTop (𝓝 (1 * P)) := by
  intro h
  have := (abs_ratio_lt_one_iff (k := 1) (dt := 5 / 2) one_pos).1
    (abs_ratio_lt_one_of_tendsto one_pos h)
  norm_num at this

end LinearReservoir
