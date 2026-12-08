/-
Copyright (c) 2026 Kevin Rajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Rajan
-/
module

public import QuantumInfo.Capacity.Capacity

/-!
# An unregularized coherent-information counterexample

The qubit identity channel disproves the proposed capacity formula.

## i. Overview

The qubit identity channel disproves the informal statement
`CPTPMap.quantumCapacity_eq_piProd_coherentInfo`.

## ii. Key results

The right-hand set is unbounded above, so its real `sSup` is zero. The identity
channel has positive quantum capacity.

## iii. Table of contents

- A. Coherent information of the identity
- B. The counterexample

## iv. References

See `QuantumInfo.Capacity.Capacity` for the informal statement.
-/

@[expose] public section

noncomputable section

namespace CPTPMap

/-! ## A. Coherent information of the identity -/

private lemma coherentInfo_id_eq_entropy {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) : coherentInfo ρ id = Sᵥₙ ρ := by
  have h : (id (dIn := d)).prod (id (dIn := d)) = id (dIn := d × d) := by
    apply CPTPMap.ext
    simp [prod, id_map, MatrixMap.kron_id_id]
  simp [coherentInfo, h, qConditionalEnt, Sᵥₙ_of_partial_eq, MState.purify_spec]

private lemma entropy_uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    Sᵥₙ (MState.uniform : MState d) = Real.log (Fintype.card d) := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  simp only [MState.uniform, MState.coe_ofClassical, HermitianMat.cfc_diagonal,
    HermitianMat.trace_diagonal, Function.comp_apply]
  exact Hₛ_uniform (α := d)

/-- On the maximally mixed input, `n` qubit identity uses have coherent information `n log 2`. -/
lemma piProd_coherentInfo_uniform_qubit_id (n : ℕ) :
    coherentInfo (MState.uniform : MState (Fin n → Fin 2))
      (piProd (fun (_ : Fin n) ↦ id (dIn := Fin 2))) = (n : ℝ) * Real.log 2 := by
  rw [piProd_id, coherentInfo_id_eq_entropy, entropy_uniform]
  simp [Fintype.card_pi, Real.log_pow]

/-- The set of unregularized coherent information values for the qubit identity is unbounded. -/
lemma not_bddAbove_piProd_coherentInfo_qubit_id :
    ¬ BddAbove {r : ℝ | ∃ n ρ, r = coherentInfo ρ
      (piProd (fun (_ : Fin n) ↦ id (dIn := Fin 2)))} := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (b / Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgt := (div_lt_iff₀ hlog).mp hn
  have hm : (n : ℝ) * Real.log 2 ∈ {r : ℝ | ∃ k ρ, r = coherentInfo ρ
      (piProd (fun (_ : Fin k) ↦ id (dIn := Fin 2)))} := by
    exact ⟨n, MState.uniform, (piProd_coherentInfo_uniform_qubit_id n).symm⟩
  exact hgt.not_ge (hb hm)

/-! ## B. The counterexample -/

section

open scoped BigOperators Matrix ComplexOrder MatrixOrder

variable {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]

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

end

/-- A fixed error tolerance already bounds the achievable rates of the qubit identity. -/
private lemma bddAbove_achievesRate_qubit_id :
    BddAbove {R | (id (dIn := Fin 2)).AchievesRate R} := by
  refine ⟨3, ?_⟩
  intro R hR
  have hr : (id (dIn := Fin 2)).AchievesRate R := hR
  obtain ⟨n, hn, m, B, ⟨E, D, rfl⟩, hrate, happ⟩ := hr (1/2) (by norm_num)
  have hdim : (1 - (1/2 : ℝ))^2 * m ≤ (2 : ℝ)^n := by
    simpa [Fintype.card_pi] using
      card_mul_sq_le_of_factor ((piProd fun _ : Fin n ↦ id (dIn := Fin 2)).compose E)
        D (by norm_num : (1/2 : ℝ) ≤ 1) happ
  change R ≤ (3 : ℝ)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hm : m = 0
  · subst m
    simp at hrate
    nlinarith
  have hmpos : 0 < (m : ℝ) := by positivity
  have hmle : (m : ℝ) ≤ (2 : ℝ)^(n + 2) := by
    rw [pow_add]
    norm_num at hdim ⊢
    linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hmpos hmle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  push_cast at hlog
  nlinarith

/-- The qubit identity has quantum capacity at least one bit per use. -/
lemma one_le_quantumCapacity_qubit_id : 1 ≤ (id (dIn := Fin 2)).quantumCapacity := by
  apply le_csSup bddAbove_achievesRate_qubit_id
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
    (id_achievesRate_log_dim (d₁ := Fin 2))

/-- The real supremum of the unbounded coherent-information set is zero. -/
lemma sSup_piProd_coherentInfo_qubit_id_eq_zero :
    sSup {r : ℝ | ∃ n ρ, r = coherentInfo ρ (piProd (fun (_ : Fin n) ↦ id (dIn := Fin 2)))} = 0 :=
  Real.sSup_of_not_bddAbove not_bddAbove_piProd_coherentInfo_qubit_id

/-- The qubit identity disproves the unregularized formula in the informal lemma
`quantumCapacity_eq_piProd_coherentInfo`. -/
lemma quantumCapacity_ne_piProd_coherentInfo_qubit_id :
    (id (dIn := Fin 2)).quantumCapacity ≠ sSup {r : ℝ | ∃ n ρ, r = coherentInfo ρ
      (piProd (fun (_ : Fin n) ↦ id (dIn := Fin 2)))} := by
  rw [sSup_piProd_coherentInfo_qubit_id_eq_zero]
  exact ne_of_gt (zero_lt_one.trans_le one_le_quantumCapacity_qubit_id)

end CPTPMap
