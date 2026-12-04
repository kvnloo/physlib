/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hermes (matt), independent confirmation of the s2-a finding
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.Perm
/-!
# Counterexample to the informal lemmas `isFull_of_isFull` and `perm_uncontractedList`

Both informal statements in `WickContraction/Perm.lean` are false as stated: `Perm` only says the
Wick terms are equal, and a zero time-contraction factor makes terms equal regardless of shape.
-/

open FieldSpecification WickContraction

@[expose] public noncomputable section

namespace PermCounterexample

/-- one bosonic species, trivial labels -/
def spec : FieldSpecification where
  Field := Unit
  PositionLabel _ := Unit
  AsymptoticLabel _ := Unit
  statistic _ := .bosonic

noncomputable def p : (Σ f, spec.AsymptoticLabel f) × Momentum 3 := (⟨(), ()⟩, 0)

noncomputable def fs : List spec.FieldOp := List.replicate 4 (.inAsymp p)

/-- Λ₁ = {{0,1},{2,3}} : full -/
def L1 : WickContraction 4 := ⟨{{0, 1}, {2, 3}}, by decide⟩
/-- Λ₂ = {{1,2}} : not full (0 and 3 uncontracted); a different partial contraction from s2-a's -/
def L2 : WickContraction 4 := ⟨{{1, 2}}, by decide⟩

lemma get_fs (i : Fin fs.length) : fs.get i = .inAsymp p := by
  change (List.replicate 4 (FieldOp.inAsymp p))[i.val] = _
  simp only [List.getElem_replicate]

lemma compliant (c : WickContraction fs.length) : GradingCompliant fs c := by
  intro a; rfl

lemma term_zero (c : WickContraction fs.length) (a : c.1) : wickTerm (φs := fs) c = 0 := by
  have ht : timeContract (φs := fs) c = 0 := by
    unfold timeContract
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    apply Subtype.ext
    change WickAlgebra.timeContract (fs.get (c.fstFieldOfContract a))
      (fs.get (c.sndFieldOfContract a)) = 0
    rw [get_fs, get_fs, WickAlgebra.timeContract_inAsymp_inAsymp]
  simp [wickTerm, ht]

lemma perm12 : WickContraction.Perm (φs := fs) L1 L2 := by
  unfold WickContraction.Perm
  have m1 : ({0, 1} : Finset (Fin 4)) ∈ L1.1 := by decide
  have m2 : ({1, 2} : Finset (Fin 4)) ∈ L2.1 := by decide
  rw [term_zero L1 ⟨_, m1⟩, term_zero L2 ⟨_, m2⟩]

lemma L1_full : IsFull L1 := by decide
lemma L2_not_full : ¬ IsFull L2 := by decide

lemma len : (uncontractedListGet (φs := fs) L1).length ≠ (uncontractedListGet (φs := fs) L2).length := by
  have h1 : L1.uncontractedList.length = 0 := by decide
  have h2 : L2.uncontractedList.length = 2 := by decide
  change L1.uncontractedList.length ≠ L2.uncontractedList.length
  rw [h1, h2]; decide

theorem not_isFull_of_isFull :
    ¬ (∀ {𝓕 : FieldSpecification} {φs : List 𝓕.FieldOp}
      {φsΛ₁ φsΛ₂ : WickContraction φs.length},
      WickContraction.Perm (φs := φs) φsΛ₁ φsΛ₂ →
      GradingCompliant φs φsΛ₁ → GradingCompliant φs φsΛ₂ →
      IsFull φsΛ₁ → IsFull φsΛ₂) := fun h =>
  L2_not_full (h perm12 (compliant L1) (compliant L2) L1_full)

theorem not_perm_uncontractedList :
    ¬ (∀ {𝓕 : FieldSpecification} {φs : List 𝓕.FieldOp}
      {φsΛ₁ φsΛ₂ : WickContraction φs.length},
      WickContraction.Perm (φs := φs) φsΛ₁ φsΛ₂ →
      GradingCompliant φs φsΛ₁ → GradingCompliant φs φsΛ₂ →
      (uncontractedListGet (φs := φs) φsΛ₁).Perm (uncontractedListGet (φs := φs) φsΛ₂)) := fun h =>
  len (h perm12 (compliant L1) (compliant L2)).length_eq

/-- Corrected minimal statement: fullness transfers once the uncontracted *lists* are
permutations (the old hypothesis `Perm` = equal Wick terms is too weak to give this). -/
theorem isFull_of_uncontractedList_perm {n : ℕ} {c₁ c₂ : WickContraction n}
    (h : c₁.uncontractedList.Perm c₂.uncontractedList) (hf : IsFull c₁) : IsFull c₂ := by
  have h1 : c₁.uncontractedList.toFinset = c₁.uncontracted := uncontractedList_toFinset c₁
  have h2 : c₂.uncontractedList.toFinset = c₂.uncontracted := uncontractedList_toFinset c₂
  unfold IsFull at hf ⊢
  rw [← h2]
  rw [← h1] at hf
  ext x
  have := h.mem_iff (a := x)
  simp only [Finset.ext_iff, List.mem_toFinset, Finset.notMem_empty, iff_false] at hf ⊢
  simpa [this] using hf x

end PermCounterexample

end

