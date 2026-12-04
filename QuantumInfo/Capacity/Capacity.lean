/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Mixed.Fidelity

/-!
# Quantum Capacity

## i. Overview

This file focuses on defining and proving theorems about the quantum capacity, the maximum
asymptotic rate at which quantum information can be coherently transmitted through a quantum
channel. The precise definition is not consistent in the literature, see
`QuantumInfo/Capacity/Capacity_doc.lean` for a note on what has been used and how that was used
to arrive at the following definition:

 1. A channel A `Emulates` another channel B if there are D and E such that D∘A∘E = B.
 2. A channel A `εApproximates` channel B (of the same dimensions) if for every state ρ, the
    fidelity F(A(ρ), B(ρ)) is at least 1-ε.
 3. A channel A `AchievesRate` R:ℝ if for every ε>0, n copies of A emulates some channel B such
    that log2(dimout(B))/n ≥ R, and that B is εApproximately the identity.
 4. The `quantumCapacity` of the channel A is the supremum of the achievable rates, i.e.
    `sSup { R : ℝ | AchievesRate A R }`.

## ii. Key results

The most basic facts:
 * `emulates_self`: Every channel emulates itself.
 * `emulates_trans`: If A emulates B and B emulates C, then A emulates C. (That is, emulation
   is an ordering.)
 * `εApproximates A B ε` is equivalent to the existence of some δ (depending on ε and dims(A))
   so that |A-B| has diamond norm at most δ, and δ→0 as ε→0.
 * `achievesRate_0`: Every channel out of a nonempty space achievesRate 0. So, in that case,
   the set of achievable rates is Nonempty.
 * If a channel achievesRate R₁, it also achievesRate every R₂ ≤ R₁, i.e. it is an interval
   extending left towards -∞. Achievable rates are `¬BddBelow`.
 * `bddAbove_achievesRate`: A channel C : dimX → dimY cannot achievesRate R with
   `R > log2(min(dimX, dimY))`. Thus, the interval is `BddAbove`.

The nice lemmas we would want:
 * Capacity of a replacement channel is zero.
 * Capacity of an identity channel is `log2(D)`.
 * Capacity is superadditive under tensor products. (That is, at least additive. Showing that
   it isn't _exactly_ additive, unlike classical capacity which is additive, is a much harder
   task.)
 * Capacity of a kth tensor power is exactly k times the capacity of the original channel.
 * Capacity does not decrease under tensor sums.
 * Capacity does not increase under composition.

Then, we should show that our definition is equivalent to some above. Most, except (3), should
be not too hard to prove.

Then the LSD theorem establishes that the single-copy coherent information is a lower bound.
This is stated in `coherentInfo_le_quantumCapacity`. The corollary, that the n-copy coherent
information converges to the capacity, is `quantumCapacity_eq_piProd_coherentInfo`.

TODO: The only notion of "capacity" here currently is "quantum capacity" in the usual sense.
But there are several non-equal capacities relevant to quantum channels, see e.g. [Watrous's
notes](https://cs.uwaterloo.ca/~watrous/TQI/TQI.8.pdf) for a list:
 * Quantum capacity (`quantumCapacity`)
 * Quantum 1-shot capacity
 * Entanglement-assisted classical capacity
 * Qss, the quantum side-channel capacity
 * Holevo capacity, aka Holevo χ. The Holevo–Schumacher–Westmoreland theorem as a major theorem
 * Entanglement-assisted Holevo capacity
 * Entanglement-assisted quantum capacity
 * One- and two-way distillable entanglement

And other important theorems like superdense coding, nonadditivity, superactivation.

## iii. Table of contents

- A. Basic definitions
- B. Emulation between channels
- C. Approximation between channels
- D. Achievable rates
- E. The quantum capacity

## iv. References

* Watrous's notes, Chapter 8 of The Theory of Quantum Information. [ref: watrous_tqi_ch8]
-/

@[expose] public section

namespace CPTPMap

variable {d₁ d₂ d₃ d₄ d₅ d₆ : Type*}
variable [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄] [Fintype d₅] [Fintype d₆]
variable [DecidableEq d₁] [DecidableEq d₂]

/-!

## A. Basic definitions

-/

variable [DecidableEq d₃] [DecidableEq d₄] in
/--
A channel Λ₁ `Emulates` another channel Λ₂ if there are D and E such that D∘Λ₁∘E = Λ₂.
-/
def Emulates (Λ₁ : CPTPMap d₁ d₂) (Λ₂ : CPTPMap d₃ d₄) : Prop :=
  ∃ (E : CPTPMap d₃ d₁) (D : CPTPMap d₂ d₄), D.compose (Λ₁.compose E) = Λ₂

/--
A channel A `εApproximates` channel B of the same dimensions if for every state ρ, the
fidelity F(A(ρ), B(ρ)) is at least 1-ε.
-/
def εApproximates (A B : CPTPMap d₁ d₂) (ε : ℝ) : Prop :=
  ∀ (ρ : MState d₁), (A ρ).fidelity (B ρ) ≥ 1-ε

/--
A channel A `AchievesRate` R:ℝ if for every ε>0, some n copies of A emulates a channel B such
that log2(dimout(B))/n ≥ R, and that B εApproximates the identity channel.
-/
def AchievesRate (A : CPTPMap d₁ d₂) (R : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 →
    ∃ n > 0, ∃ (dimB : ℕ) (B : CPTPMap (Fin dimB) (Fin dimB)),
      (CPTPMap.piProd (fun (_ : Fin n) ↦ A)).Emulates B ∧
      Real.logb 2 dimB ≥ R*n ∧
      B.εApproximates CPTPMap.id ε

/-- The quantum capacity of a channel A: the supremum of all rates R such that
`A.AchievesRate R`, i.e. the maximum asymptotic rate at which quantum information can be
coherently transmitted through the channel. -/
noncomputable def quantumCapacity (A : CPTPMap d₁ d₂) : ℝ :=
  sSup { R : ℝ | AchievesRate A R }

/-!

## B. Emulation between channels

-/

section emulates
variable [DecidableEq d₃] [DecidableEq d₄] [DecidableEq d₅]

/-- Every quantum channel emulates itself. -/
@[refl]
theorem emulates_self (Λ : CPTPMap d₁ d₂) : Λ.Emulates Λ :=
  ⟨CPTPMap.id, CPTPMap.id, by simp⟩

/-- If a quantum channel A emulates B, and B emulates C, then A emulates C. -/
@[trans]
theorem emulates_trans (Λ₁ : CPTPMap d₁ d₂) (Λ₂ : CPTPMap d₃ d₄) (Λ₃ : CPTPMap d₅ d₆)
    (h₁₂ : Λ₁.Emulates Λ₂) (h₂₃ : Λ₂.Emulates Λ₃) : Λ₁.Emulates Λ₃ := by
  obtain ⟨E₁, D₁, hED₁⟩ := h₁₂
  obtain ⟨E₂, D₂, hED₂⟩ := h₂₃
  exact ⟨E₁.compose E₂, D₂.compose D₁, by classical simp [← hED₁, ← hED₂, compose_assoc]⟩

end emulates

/-!

## C. Approximation between channels

-/

section εApproximates

/-- Every quantum channel perfectly approximates itself, that is, `εApproximates` with `ε = 0`. -/
theorem εApproximates_self (Λ : CPTPMap d₁ d₂) : Λ.εApproximates Λ 0 :=
  fun ρ ↦ ((Λ ρ).fidelity_self_eq_one.trans (sub_zero 1).symm).ge

/-- If a quantum channel A approximates B with ε₀, it also approximates B with all larger ε₁. -/
theorem εApproximates_monotone {A B : CPTPMap d₁ d₂} {ε₀ : ℝ} (h : A.εApproximates B ε₀)
    {ε₁ : ℝ} (h₂ : ε₀ ≤ ε₁) : A.εApproximates B ε₁ :=
  fun ρ ↦ (tsub_le_tsub_left h₂ 1).trans (h ρ)

end εApproximates

/-!

## D. Achievable rates

-/

section AchievesRate

/-- Every quantum channel out of a nonempty space achieves at least a rate of zero. -/
theorem achievesRate_0 (Λ : CPTPMap d₁ d₂) [Nonempty d₁] : Λ.AchievesRate 0 := fun ε hε => by
  have : Nonempty d₂ := Λ.toPTPMap.nonemptyOut
  refine ⟨1, one_pos, 1, default, ⟨default, default, Subsingleton.elim _ _⟩, by norm_num, ?_⟩
  simpa [show (default : CPTPMap (Fin 1) (Fin 1)) = id from Subsingleton.elim _ _] using
    εApproximates_monotone (εApproximates_self (id (dIn := Fin 1))) hε.le

/-- The identity channel on D dimensional space achieves a rate of log2(D). -/
theorem id_achievesRate_log_dim :
    (id (dIn := d₁)).AchievesRate (Real.logb 2 (Fintype.card d₁)) := by
  intro ε hε
  use 1, zero_lt_one, Fintype.card d₁, id
  constructor
  · --piProd of id's is id, then use emulates_self up to equivalence
    rw [show (fun (_ : Fin 1) ↦ id (dIn := d₁)) = (fun _ ↦ id) from rfl, piProd_id]
    exact let σ := Fintype.equivFinOfCardEq (by simp +decide :
            Fintype.card (Fin 1 → d₁) = Fintype.card d₁)
      ⟨ofEquiv σ.symm, ofEquiv σ, by ext1; simp⟩
  constructor
  · norm_num
  · exact εApproximates_monotone (εApproximates_self id) hε.le

/-- A channel cannot achieve a rate greater than log2(D), where D is the input dimension.

  Formal statement: (Λ : CPTPMap d₁ d₂) {R : ℝ}
      (hR : Real.logb 2 (Fintype.card d₁) < R) : ¬Λ.AchievesRate R
  -/
informal_lemma not_achievesRate_gt_log_dim_in where
  deps := [``AchievesRate, ``Emulates, ``εApproximates]
  tag := "QI-cap-rateIn"

section DimensionBounds

open scoped BigOperators Matrix ComplexOrder MatrixOrder

/-- Fidelity with a basis state is the square root of its diagonal probability. -/
private lemma fidelity_pure_basis (ρ : MState d₁) (i : d₁) :
    ρ.fidelity (MState.pure (Ket.basis i)) = Real.sqrt (ρ.m i i).re := by
  let p : d₁ → ℝ := fun j ↦ if i = j then 1 else 0
  have hp : (MState.pure (Ket.basis i)).M = HermitianMat.diagonal ℂ p := by
    apply HermitianMat.ext
    ext a b
    change (MState.pure (Ket.basis i)).m a b = _
    simp only [MState.pure_apply, Ket.basis, Ket.apply, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, p]
    split_ifs <;> simp_all
  rw [MState.fidelity_symm, MState.fidelity, hp]
  simp only [HermitianMat.sqrt, HermitianMat.cfc_diagonal]
  have hs : Real.sqrt ∘ p = p := by
    funext j
    by_cases h : i = j <;> simp [p, h]
  rw [hs]
  let q : d₁ → ℝ := fun j ↦ if i = j then (ρ.m i i).re else 0
  have hq : ρ.M.conj (HermitianMat.diagonal ℂ p).mat = HermitianMat.diagonal ℂ q := by
    apply HermitianMat.ext
    rw [HermitianMat.conj_apply_mat, (HermitianMat.diagonal ℂ p).conjTranspose_mat]
    simp only [HermitianMat.diagonal_mat]
    ext a b
    change _ = Matrix.diagonal (fun j => (q j : ℂ)) a b
    simp only [Matrix.diagonal_apply, p, q]
    have hre : ((ρ.m i i).re : ℂ) = ρ.m i i := by
      exact congrFun ρ.Hermitian.coe_re_diag i
    by_cases hab : a = b
    · subst b
      by_cases hia : i = a
      · subst a
        simp [hre]
      · simp [hia]
    · by_cases hia : i = a <;> by_cases hib : i = b <;>
        simp_all [Ne.symm hab]
  rw [hq, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp [q, apply_ite]

/-- The diagonal success probabilities of a channel factoring through an intermediate space sum
to at most its dimension. Thus uniformly high fidelity requires a large intermediate space. -/
private lemma card_mul_sq_le_of_factor (E : CPTPMap d₁ d₂) (D : CPTPMap d₂ d₁) {ε : ℝ}
    (hε : ε ≤ 1) (h : (D.compose E).εApproximates id ε) :
    (1 - ε)^2 * Fintype.card d₁ ≤ (Fintype.card d₂ : ℝ) := by
  let T : HermitianMat d₁ ℂ := PTPMap.instFunLike.coe D.toPTPMap (1 : HermitianMat d₂ ℂ)
  have htrace : T.trace = Fintype.card d₂ := by
    rw [HermitianMat.trace_eq_re_trace]
    change Complex.re ((D.map 1).trace) = _
    rw [D.TP, Matrix.trace_one, Complex.natCast_re]
  have hdiag (i : d₁) : (1 - ε)^2 ≤ (T.mat i i).re := by
    let ψ := MState.pure (Ket.basis i)
    have hfid := h ψ
    rw [compose_eq, id_MState, fidelity_pure_basis] at hfid
    have hle : (D (E ψ)).M ≤ T :=
      ContinuousOrderHomClass.map_monotone D.toPTPMap (E ψ).le_one
    have hm := Matrix.PosSemidef.diag_mono (show (D (E ψ)).m ≤ T.mat from hle) i
    have hn := (D (E ψ)).psd.diag_nonneg (i := i)
    calc
      (1 - ε)^2 ≤ ((D (E ψ)).m i i).re := by
        rw [← Real.sq_sqrt (show 0 ≤ ((D (E ψ)).m i i).re from hn.1)]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hε) hfid 2
      _ ≤ (T.mat i i).re := hm.1
  calc
    (1 - ε)^2 * Fintype.card d₁ = ∑ _ : d₁, (1 - ε)^2 := by simp [mul_comm]
    _ ≤ ∑ i, (T.mat i i).re := Finset.sum_le_sum fun i _ => hdiag i
    _ = T.trace := by
      rw [HermitianMat.trace_eq_re_trace, Matrix.trace, map_sum]
      rfl
    _ = Fintype.card d₂ := htrace

/-- A uniform lower bound on the intermediate dimension gives an asymptotic rate bound. -/
private lemma rate_le_log_of_dimension_bound {K : ℕ} {R : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (n m : ℕ), 0 < n ∧ R * n ≤ Real.logb 2 m ∧ (1 - ε)^2 * m ≤ (K : ℝ)^n) :
    R ≤ Real.logb 2 K := by
  by_contra! hR
  let L := Real.logb 2 K
  -- Choose the error so that its logarithmic cost is only half the rate gap.
  let gap := (L - R) / 2
  have hgap : gap < 0 := by dsimp [gap, L]; linarith
  let t : ℝ := 2 ^ gap
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht₁ : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hgap
  let ε := 1 - Real.sqrt t
  have hε : 0 < ε := sub_pos.mpr <| by simpa using Real.sqrt_lt_sqrt ht.le ht₁
  have hε₁ : ε ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  obtain ⟨n, m, hn, hrate, hdim⟩ := h ε hε hε₁
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans (Real.log2_le_logb K)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < m := by
    by_contra! hm
    have hm₀ : m = 0 := Nat.eq_zero_of_le_zero hm
    rw [hm₀, Nat.cast_zero, Real.logb_zero] at hrate
    exact (not_le_of_gt (mul_pos (hL.trans_lt hR) (by positivity))) hrate
  have hdim' : t * m ≤ (K : ℝ)^n := by
    simpa only [ε, sub_sub_cancel, Real.sq_sqrt ht.le] using hdim
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (mul_pos ht (Nat.cast_pos.mpr hm)) hdim'
  rw [Real.logb_mul ht.ne' (Nat.cast_pos.mpr hm).ne', Real.logb_pow] at hlog
  have hlogt : Real.logb 2 t = gap := Real.logb_rpow (by norm_num) (by norm_num)
  rw [hlogt] at hlog
  change gap + Real.logb 2 m ≤ (n : ℝ) * L at hlog
  have hg : gap = (L - R) / 2 := rfl
  have hmul := mul_nonneg (sub_nonneg.mpr (show L ≤ R from hR.le)) (sub_nonneg.mpr hn₁)
  nlinarith

/-- A channel cannot achieve a rate greater than log2(D), where D is the output dimension. -/
theorem not_achievesRate_gt_log_dim_out (Λ : CPTPMap d₁ d₂) {R : ℝ}
    (hR : Real.logb 2 (Fintype.card d₂) < R) : ¬Λ.AchievesRate R := by
  intro h
  refine hR.not_ge (rate_le_log_of_dimension_bound fun ε hε hε₁ => ?_)
  obtain ⟨n, hn, m, B, ⟨E, D, rfl⟩, hrate, happ⟩ := h ε hε
  refine ⟨n, m, hn, hrate, ?_⟩
  simpa [Fintype.card_pi] using
    card_mul_sq_le_of_factor ((piProd fun _ : Fin n => Λ).compose E) D hε₁ happ

end DimensionBounds

/-- The achievable rates are bounded above by the logarithm of the output dimension. -/
theorem bddAbove_achievesRate (Λ : CPTPMap d₁ d₂) : BddAbove {R | Λ.AchievesRate R} := by
  refine ⟨Real.logb 2 (Fintype.card d₂), ?_⟩
  intro R h
  exact le_of_not_gt fun hR => not_achievesRate_gt_log_dim_out Λ hR h

/-- Local input-dimension bound for the capacity proof, independent of the public stub. -/
private lemma not_achievesRate_gt_log_dim_in_aux (Λ : CPTPMap d₁ d₂) {R : ℝ}
    (hR : Real.logb 2 (Fintype.card d₁) < R) : ¬Λ.AchievesRate R := by
  intro h
  refine hR.not_ge (rate_le_log_of_dimension_bound fun ε hε hε₁ => ?_)
  obtain ⟨n, hn, m, B, ⟨E, D, rfl⟩, hrate, happ⟩ := h ε hε
  refine ⟨n, m, hn, hrate, ?_⟩
  simpa [Fintype.card_pi] using
    card_mul_sq_le_of_factor E (D.compose (piProd fun _ : Fin n => Λ)) hε₁
      (by simpa only [compose_assoc] using happ)

end AchievesRate

/-!

## E. The quantum capacity

-/

section capacity

/-- Quantum channel capacity is nonnegative for channels out of a nonempty space. -/
theorem zero_le_quantumCapacity (Λ : CPTPMap d₁ d₂) [Nonempty d₁] :
    0 ≤ Λ.quantumCapacity := by
  by_cases h : BddAbove {R | Λ.AchievesRate R}
  · exact le_csSup h (achievesRate_0 Λ)
  · exact (Real.sSup_of_not_bddAbove h).ge

/-- Quantum channel capacity is at most log2(D), where D is the input dimension. -/
theorem quantumCapacity_ge_log_dim_in (Λ : CPTPMap d₁ d₂) :
    Λ.quantumCapacity ≤ Real.logb 2 (Fintype.card d₁) := by
  unfold quantumCapacity
  rcases Set.eq_empty_or_nonempty {R | Λ.AchievesRate R} with h | h
  · rw [h, Real.sSup_empty]
    exact (Nat.cast_nonneg _).trans (Real.log2_le_logb _)
  · apply csSup_le h
    intro R hR
    exact le_of_not_gt fun hlt => not_achievesRate_gt_log_dim_in_aux Λ hlt hR

/-- The LSD (Lloyd-Shor-Devetak) theorem: the quantum capacity is at least as large the
single-copy coherent information. The "coherent information" is used in literature to refer to
both a function of state and a channel (`coherentInfo`), or a function of just a channel. In
the latter case, the state is implicitly maximized over. Here we use the former definition and
state that the lower bound is true for all states.

Formal statement: (Λ : CPTPMap d₁ d₂) (ρ : MState d₁) :
    coherentInfo ρ Λ ≤ Λ.quantumCapacity
-/
informal_lemma coherentInfo_le_quantumCapacity where
  deps := [``quantumCapacity, ``coherentInfo]
  tag := "QI-cap-LSD"

/-- The quantum capacity is the limit of the coherent information of n-copy uses of the channel.

  Formal statement: (Λ : CPTPMap d₁ d₂) : Λ.quantumCapacity =
      sSup { r : ℝ | ∃ n ρ, r = coherentInfo ρ (CPTPMap.piProd (fun (_ : Fin n) ↦ Λ))}
  -/
informal_lemma quantumCapacity_eq_piProd_coherentInfo where
  deps := [``quantumCapacity, ``coherentInfo, ``CPTPMap.piProd]
  tag := "QI-cap-nCopy"

end capacity
