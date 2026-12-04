/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Physlib.Relativity.Bispinors.Pauli.ToTensor
public import Physlib.Meta.Informal.Basic
/-!

## Bispinors

-/

@[expose] public section

open Matrix
open MatrixGroups
open Complex
open TensorProduct
open Fermion
noncomputable section
namespace complexLorentzTensor
open Lorentz
open PauliMatrix
/-!

## Definitions

-/
open TensorSpecies
open Tensor

TODO "Refactor bispinors to define e.g.
  `bispinorEquiv : ComplexVector ≃ₗ[ℂ] LeftHandedWeyl ⊗[ℂ] RightHandedWeyl`."

/-- A bispinor `pᵃᵃ` created from a lorentz vector `p^μ`. -/
def contrBispinorUp (p : ℂT[.up]) : ℂT[.upL, .upR] := permT id (IsReindexing.auto)
  {pauliCo | μ α β ⊗ p | μ}ᵀ

/-- A bispinor `pₐₐ` created from a lorentz vector `p^μ`. -/
def contrBispinorDown (p : ℂT[.up]) : ℂT[.downL, .downR] := permT id (IsReindexing.auto)
  {εL' | α α' ⊗ εR' | β β' ⊗ contrBispinorUp p | α β}ᵀ

/-- A bispinor `pᵃᵃ` created from a lorentz vector `p_μ`. -/
def coBispinorUp (p : ℂT[.down]) : ℂT[.upL, .upR] := permT id (IsReindexing.auto)
  {σ^^^ | μ α β ⊗ p | μ}ᵀ

/-- A bispinor `pₐₐ` created from a lorentz vector `p_μ`. -/
def coBispinorDown (p : ℂT[.down]) : ℂT[.downL, .downR] := permT id (IsReindexing.auto)
  {εL' | α α' ⊗ εR' | β β' ⊗ coBispinorUp p | α β}ᵀ

/-!

## Basic equalities.

-/

/-- Raising both Weyl indices after lowering them recovers the original tensor. -/
private lemma raise_lower_weyl (t : ℂT[.upL, .upR]) :
    {t | α β =
      εL | α α' ⊗ εR | β β' ⊗
        (permT id IsReindexing.auto
          {εL' | α'' α' ⊗ εR' | β'' β' ⊗ t | α'' β''}ᵀ : ℂT[.downL, .downR]) | α' β' }ᵀ := by
  let lower : ℂT[.upL, .upR] →ₗ[ℂ] ℂT[.downL, .downR] :=
    permT id IsReindexing.auto ∘ₗ contrT 2 0 3 (contrT_decide rfl) ∘ₗ
      contrT 4 2 5 (contrT_decide rfl) ∘ₗ prodT (prodT εL' εR')
  let raise : ℂT[.downL, .downR] →ₗ[ℂ] ℂT[.upL, .upR] :=
    permT ![0, 1] IsReindexing.auto ∘ₗ contrT 2 1 3 (contrT_decide rfl) ∘ₗ
      contrT 4 3 5 (contrT_decide rfl) ∘ₗ prodT (prodT εL εR)
  change LinearMap.id (R := ℂ) t = (raise ∘ₗ lower) t
  apply DFunLike.congr_fun
  -- It suffices to check the composition on the Weyl tensor basis.
  apply (Tensor.basis _).ext
  intro a
  simp only [raise, lower, LinearMap.id_apply, LinearMap.comp_apply]
  rw [basis_eq_ofGaussianInt]
  conv_rhs =>
    simp only [leftMetric_eq_ofGaussianInt, rightMetric_eq_ofGaussianInt,
      dualLeftMetric_eq_ofGaussianInt, dualRightMetric_eq_ofGaussianInt,
      prodT_ofGaussianInt_ofGaussianInt, contrT_ofGaussianInt, permT_ofGaussianInt]
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [ofGaussianInt_basis_repr_apply]
  -- The combined metric contraction reduces to the identity in Gaussian integer coordinates.
  congr 1
  decide +revert +kernel

/-- The up-index bispinor of a contravariant vector is recovered by contracting its
down-index bispinor with the left and right Weyl metrics. -/
lemma contrBispinorUp_eq_metric_contr_contrBispinorDown (p : ℂT[.up]) :
    {contrBispinorUp p | α β =
      εL | α α' ⊗ εR | β β' ⊗ contrBispinorDown p | α' β' }ᵀ := by
  exact raise_lower_weyl (contrBispinorUp p)

/-- The up-index bispinor of a covariant vector is recovered by contracting its
down-index bispinor with the left and right Weyl metrics. -/
lemma coBispinorUp_eq_metric_contr_coBispinorDown (p : ℂT[.down]) :
    {coBispinorUp p | α β =
      εL | α α' ⊗ εR | β β' ⊗ coBispinorDown p | α' β' }ᵀ := by
  exact raise_lower_weyl (coBispinorUp p)

end complexLorentzTensor
end
