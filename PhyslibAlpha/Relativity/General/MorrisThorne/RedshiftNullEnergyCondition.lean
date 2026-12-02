/-
Copyright (c) 2026 Harsha Vankayalapati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harsha Vankayalapati
-/
module

public import PhyslibAlpha.Relativity.General.MorrisThorne.NullEnergyCondition
public import PhyslibAlpha.Relativity.General.MorrisThorne.RedshiftRicci

/-!

# A traversable wormhole violates the null energy condition at its throat

For a static, spherically symmetric Morris-Thorne wormhole with any smooth redshift function `Φ`,
the flaring-out condition at the throat forces a violation of the null energy condition.

## i. Overview

Throughout, `G : ℝ` is Newton's constant and `c : SpeedOfLight` is the speed of light; take
`c = 1` for units in which it is one. Consider the metric
`c² e^{2Φ(r)} dt² - (1 - b(r)/r)⁻¹ dr² - r² dΩ²` of signature `(+,-,-,-)` with smooth `Φ` and `b`
(`morrisThorneRedshiftMetric`), supported by the stress-energy tensor
`T_{ab} = c⁴ / (8 π G) G_{ab}` required by Einstein's equations (`requiredStressEnergy`). A
*throat* is a radius `r₀ > 0` with `b(r₀) = r₀`, and *flaring out* is `b'(r₀) < 1`. The redshift
function is finite at the throat because it is smooth.

The mass density `ρ` and the radial pressure `p_r` seen by the static observers
(`requiredDensity`, `requiredRadialPressure`) satisfy
`ρ + p_r / c² = c² (r b' - b + 2 r (r - b) Φ') / (8 π G r³)`
(`morrisThorneRedshift_density_add_radialPressure`); the Ricci scalar cancels in the sum.

For the radial null vector `k = ∂_t + c e^{Φ} √(1 - b/r) ∂_r` (`morrisThorneRedshiftNull`), the
off-diagonal Ricci component vanishes, so
`T(k, k) = c⁴ e^{2Φ} (ρ + p_r / c²)` (`requiredStressEnergy_morrisThorneRedshift_null`).

As `r → r₀` from outside, the term `2 r (r - b) Φ'` tends to zero because `b(r₀) = r₀` and `Φ'` is
finite, so `ρ + p_r / c² → c² (b'(r₀) - 1) / (8 π G r₀²) < 0`
(`tendsto_density_add_radialPressure_morrisThorneRedshift_throat`), independently of `Φ`. Hence at
every point of the region just outside a flared-out throat `ρ + p_r / c² < 0` and the null energy
condition fails (`not_nullEnergyCondition_morrisThorneRedshift_near_throat`): a traversable static
spherically symmetric wormhole requires matter violating the null energy condition at its throat.

The coordinate `r` is singular at the throat itself (`g_rr` diverges), so the statement is about
the points arbitrarily close to the throat, as for `Φ = 0`.

## ii. Key results

- `morrisThorneRedshift_density_add_radialPressure` : the formula for `ρ + p_r / c²`.
- `requiredStressEnergy_morrisThorneRedshift_null` : `T(k, k)` for the radial null vector `k`.
- `tendsto_density_add_radialPressure_morrisThorneRedshift_throat` : the limit at the throat is
  negative.
- `not_nullEnergyCondition_morrisThorneRedshift_near_throat` : the no-go theorem.

## iii. Table of contents

- A. Mass density and radial pressure
- B. A null vector and the stress-energy tensor on it
- C. Violation of the null energy condition
- D. The throat

## iv. References

- M. S. Morris and K. S. Thorne, *Wormholes in spacetime and their use for interstellar travel:
  A tool for teaching general relativity*, Am. J. Phys. 56, 395 (1988) (in the opposite sign
  convention `(-,+,+,+)`).
- M. Visser, *Lorentzian Wormholes: From Einstein to Hawking*, AIP Press (1995), Chapter 11.

-/

@[expose] public section

noncomputable section

namespace GeneralRelativity

open Real Filter Topology
open scoped ContDiff

/-!

## A. Mass density and radial pressure

-/

section Pressure

variable {G : ℝ} {c : SpeedOfLight} {Φ b : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- The Einstein tensor component `G_tr` of the Morris-Thorne metric with a redshift function
vanishes, so the required stress-energy tensor has no `tr` component. -/
lemma requiredStressEnergy_morrisThorneRedshift_tr (hΦ : ContDiff ℝ ∞ Φ) (hb : ContDiff ℝ ∞ b)
    (hx : x ∈ morrisThorneDomain b) :
    requiredStressEnergy G c (morrisThorneRedshiftMetric c Φ b) x 0 1 = 0 := by
  simp [requiredStressEnergy, einstein, ricci_morrisThorneRedshift_tr hΦ hb hx,
    morrisThorneRedshiftMetric, Matrix.diagonal_apply]

/-- `ρ + p_r / c² = c² (r b' - b + 2 r (r - b) Φ') / (8 π G r³)` for the matter required by a
Morris-Thorne wormhole with redshift function `Φ`. -/
lemma morrisThorneRedshift_density_add_radialPressure (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ContDiff ℝ ∞ b) (hx : x ∈ morrisThorneDomain b) :
    requiredDensity G c (morrisThorneRedshiftMetric c Φ b) x
      + requiredRadialPressure G c (morrisThorneRedshiftMetric c Φ b) x / (c : ℝ) ^ 2
      = (c : ℝ) ^ 2 * (x 1 * deriv b (x 1) - b (x 1) + 2 * x 1 * (x 1 - b (x 1)) * deriv Φ (x 1))
        / (8 * π * G * x 1 ^ 3) := by
  have hc := c.val_ne_zero
  have h1 := (morrisThorneDomain.pos hx).ne'
  have h2 := (morrisThorneDomain.sub_pos hx).ne'
  simp only [requiredDensity, requiredRadialPressure, requiredStressEnergy, einstein,
    Matrix.of_apply, morrisThorneRedshiftMetric_inv hx, ricci_morrisThorneRedshift_tt hΦ hb hx,
    ricci_morrisThorneRedshift_rr hΦ hb hx]
  generalize ricciScalar (morrisThorneRedshiftMetric c Φ b) x = R
  simp only [morrisThorneRedshiftMetric, Matrix.diagonal_apply_eq, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hG : G = 0
  · simp [hG]
  field_simp
  ring

end Pressure

/-!

## B. A null vector and the stress-energy tensor on it

-/

section NullVector

variable {G : ℝ} {c : SpeedOfLight} {Φ b : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- The radially outgoing null vector `∂_t + c e^{Φ} √(1 - b/r) ∂_r`. -/
def morrisThorneRedshiftNull (c : SpeedOfLight) (Φ b : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, (c : ℝ) * (exp (Φ (x 1)) * √(1 - b (x 1) / x 1)), 0, 0]

lemma morrisThorneRedshiftNull_one_mul_self (hx : x ∈ morrisThorneDomain b) :
    (exp (Φ (x 1)) * √(1 - b (x 1) / x 1)) * (exp (Φ (x 1)) * √(1 - b (x 1) / x 1))
      = exp (2 * Φ (x 1)) * (1 - b (x 1) / x 1) := by
  have hs := Real.mul_self_sqrt (morrisThorneDomain.one_sub_pos hx).le
  have he : exp (2 * Φ (x 1)) = exp (Φ (x 1)) * exp (Φ (x 1)) := by
    rw [← exp_add]; ring_nf
  calc _ = (exp (Φ (x 1)) * exp (Φ (x 1))) * (√(1 - b (x 1) / x 1) * √(1 - b (x 1) / x 1)) := by
        ring
    _ = _ := by rw [hs, he]

lemma isNull_morrisThorneRedshiftNull (hx : x ∈ morrisThorneDomain b) :
    IsNull (Matrix.toBilin' (morrisThorneRedshiftMetric c Φ b x))
      (morrisThorneRedshiftNull c Φ b x) := by
  have h2 := (morrisThorneDomain.one_sub_pos hx)
  refine ⟨?_, fun h => ?_⟩
  · have hf := morrisThorneRedshiftNull_one_mul_self (Φ := Φ) hx
    rw [morrisThorneRedshiftMetric, toBilin'_diagonal_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, morrisThorneRedshiftNull, mul_one,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    have hinv : (1 - b (x 1) / x 1)⁻¹ * (1 - b (x 1) / x 1) = 1 := inv_mul_cancel₀ h2.ne'
    linear_combination (-(1 - b (x 1) / x 1)⁻¹ * (c : ℝ) ^ 2) * hf
      - ((c : ℝ) ^ 2 * exp (2 * Φ (x 1))) * hinv
  · have := congrFun h 0
    simp [morrisThorneRedshiftNull] at this

/-- The stress-energy tensor required by a Morris-Thorne wormhole with redshift function `Φ`,
evaluated on the null vector `morrisThorneRedshiftNull`, is `c⁴ e^{2Φ} (ρ + p_r / c²)`. -/
lemma requiredStressEnergy_morrisThorneRedshift_null (hΦ : ContDiff ℝ ∞ Φ) (hb : ContDiff ℝ ∞ b)
    (hx : x ∈ morrisThorneDomain b) :
    Matrix.toBilin' (requiredStressEnergy G c (morrisThorneRedshiftMetric c Φ b) x)
      (morrisThorneRedshiftNull c Φ b x) (morrisThorneRedshiftNull c Φ b x)
      = (c : ℝ) ^ 4 * exp (2 * Φ (x 1))
        * (requiredDensity G c (morrisThorneRedshiftMetric c Φ b) x
          + requiredRadialPressure G c (morrisThorneRedshiftMetric c Φ b) x / (c : ℝ) ^ 2) := by
  have hc := c.val_ne_zero
  have h2 := (morrisThorneDomain.one_sub_pos hx)
  have hsym := ricci_symm (isLorentzianMetricOn_morrisThorneRedshiftMetric (c := c) hΦ hb) hx 0 1
  have hT01 := requiredStressEnergy_morrisThorneRedshift_tr (G := G) (c := c) hΦ hb hx
  have hT10 : requiredStressEnergy G c (morrisThorneRedshiftMetric c Φ b) x 1 0 = 0 := by
    simp only [requiredStressEnergy, einstein, Matrix.of_apply] at hT01 ⊢
    rw [← hsym]
    simpa [morrisThorneRedshiftMetric, Matrix.diagonal_apply] using hT01
  have hf := morrisThorneRedshiftNull_one_mul_self (Φ := Φ) hx
  simp only [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    morrisThorneRedshiftNull, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, mul_zero, add_zero, zero_add, mul_one, hT01, hT10, requiredDensity,
    requiredRadialPressure, morrisThorneRedshiftMetric_inv hx, Matrix.diagonal_apply_eq]
  field_simp
  linear_combination ((c : ℝ) ^ 2
    * requiredStressEnergy G c (morrisThorneRedshiftMetric c Φ b) x 1 1) * hf

end NullVector

/-!

## C. Violation of the null energy condition

-/

section Violation

variable {G : ℝ} {c : SpeedOfLight} {Φ b : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- Where `r b' - b + 2 r (r - b) Φ' < 0`, the matter required by a Morris-Thorne wormhole with
redshift function `Φ` has `ρ + p_r / c² < 0`. -/
lemma morrisThorneRedshift_density_add_radialPressure_neg (hG : 0 < G) (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ContDiff ℝ ∞ b) (hx : x ∈ morrisThorneDomain b)
    (h : x 1 * deriv b (x 1) - b (x 1) + 2 * x 1 * (x 1 - b (x 1)) * deriv Φ (x 1) < 0) :
    requiredDensity G c (morrisThorneRedshiftMetric c Φ b) x
      + requiredRadialPressure G c (morrisThorneRedshiftMetric c Φ b) x / (c : ℝ) ^ 2 < 0 := by
  have h1 := morrisThorneDomain.pos hx
  rw [morrisThorneRedshift_density_add_radialPressure hΦ hb hx]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos c.val_pos 2) h) (by positivity)

/-- The null energy condition fails for the matter required by a Morris-Thorne wormhole with
redshift function `Φ` at every point where `r b' - b + 2 r (r - b) Φ' < 0`. -/
lemma not_nullEnergyCondition_morrisThorneRedshift (hG : 0 < G) (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ContDiff ℝ ∞ b) (hx : x ∈ morrisThorneDomain b)
    (h : x 1 * deriv b (x 1) - b (x 1) + 2 * x 1 * (x 1 - b (x 1)) * deriv Φ (x 1) < 0) :
    ¬ NullEnergyCondition (Matrix.toBilin' (morrisThorneRedshiftMetric c Φ b x))
      (Matrix.toBilin' (requiredStressEnergy G c (morrisThorneRedshiftMetric c Φ b) x)) := by
  intro hnec
  have := hnec _ (isNull_morrisThorneRedshiftNull hx)
  rw [requiredStressEnergy_morrisThorneRedshift_null hΦ hb hx] at this
  have hneg := morrisThorneRedshift_density_add_radialPressure_neg (c := c) hG hΦ hb hx h
  have := exp_pos (2 * Φ (x 1))
  nlinarith [pow_pos c.val_pos 4, mul_pos (pow_pos c.val_pos 4) this]

end Violation

/-!

## D. The throat

-/

section Throat

variable {G : ℝ} {c : SpeedOfLight} {Φ b : ℝ → ℝ} {r₀ : ℝ}

/-- The limit of `ρ + p_r / c²` at a flared-out throat is `c² (b'(r₀) - 1) / (8 π G r₀²)`,
independently of the redshift function.

- `G : ℝ` is Newton's constant.
- `c : SpeedOfLight` is the speed of light; take `c = 1` for units in which it is one. -/
lemma tendsto_density_add_radialPressure_morrisThorneRedshift_throat (G : ℝ) (c : SpeedOfLight)
    (hΦ : ContDiff ℝ ∞ Φ) (hb : ContDiff ℝ ∞ b) (hr₀ : 0 < r₀) (hthroat : b r₀ = r₀) :
    Tendsto (fun r => (c : ℝ) ^ 2 * (r * deriv b r - b r + 2 * r * (r - b r) * deriv Φ r)
      / (8 * π * G * r ^ 3)) (𝓝[>] r₀)
      (𝓝 ((c : ℝ) ^ 2 * (deriv b r₀ - 1) / (8 * π * G * r₀ ^ 2))) := by
  obtain ⟨-, hd'⟩ := contDiff_infty_iff_deriv.mp hb
  obtain ⟨-, hΦ'⟩ := contDiff_infty_iff_deriv.mp hΦ
  have hc : ContinuousAt (fun r => (c : ℝ) ^ 2 / (8 * π * G)
      * ((r * deriv b r - b r + 2 * r * (r - b r) * deriv Φ r) / r ^ 3)) r₀ :=
    continuousAt_const.mul (ContinuousAt.div
      ((((continuous_id.mul hd'.continuous).sub hb.continuous).add
        ((continuous_const.mul continuous_id).mul (continuous_id.sub hb.continuous)
          |>.mul hΦ'.continuous)).continuousAt) (by fun_prop) (by positivity))
  have hlim : (r₀ * deriv b r₀ - b r₀ + 2 * r₀ * (r₀ - b r₀) * deriv Φ r₀) / r₀ ^ 3
      = (deriv b r₀ - 1) / r₀ ^ 2 := by
    rw [hthroat]
    field_simp
    ring
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi r₀))
  rw [hlim] at this
  convert this using 2 <;> ring

/-- At a flared-out throat the quantity `r b' - b + 2 r (r - b) Φ'` is negative just outside the
throat. -/
lemma eventually_redshift_lt_nhdsGT_throat (hΦ : ContDiff ℝ ∞ Φ) (hb : ContDiff ℝ ∞ b)
    (hr₀ : 0 < r₀) (hthroat : b r₀ = r₀) (hflare : deriv b r₀ < 1) :
    ∀ᶠ r in 𝓝[>] r₀, r * deriv b r - b r + 2 * r * (r - b r) * deriv Φ r < 0 := by
  obtain ⟨-, hd'⟩ := contDiff_infty_iff_deriv.mp hb
  obtain ⟨-, hΦ'⟩ := contDiff_infty_iff_deriv.mp hΦ
  have hc : ContinuousAt (fun r => r * deriv b r - b r + 2 * r * (r - b r) * deriv Φ r) r₀ :=
    (((continuous_id.mul hd'.continuous).sub hb.continuous).add
      ((continuous_const.mul continuous_id).mul (continuous_id.sub hb.continuous)
        |>.mul hΦ'.continuous)).continuousAt
  have hneg : (fun r => r * deriv b r - b r + 2 * r * (r - b r) * deriv Φ r) r₀ < 0 := by
    simp only [hthroat, sub_self, mul_zero, zero_mul, add_zero]
    nlinarith
  exact (hc.eventually_lt continuousAt_const hneg).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi r₀))

/-- **No-go theorem for traversable wormholes.** For a static, spherically symmetric
Morris-Thorne wormhole with smooth shape function `b` and smooth, hence finite, redshift function
`Φ`, a flared-out throat (`b(r₀) = r₀`, `b'(r₀) < 1`) forces the matter required by Einstein's
equations `T_{ab} = c⁴ / (8 π G) G_{ab}` to violate the null energy condition: there is `ε > 0`
such that every point of the wormhole with `r₀ < r < r₀ + ε` lies in the region `b(r) < r`, has
`ρ + p_r / c² < 0`, and the null energy condition fails there. Here `G : ℝ` is Newton's constant,
with `0 < G`, and `c : SpeedOfLight` is the speed of light. -/
theorem not_nullEnergyCondition_morrisThorneRedshift_near_throat (hG : 0 < G)
    (hΦ : ContDiff ℝ ∞ Φ) (hb : ContDiff ℝ ∞ b) (hr₀ : 0 < r₀) (hthroat : b r₀ = r₀)
    (hflare : deriv b r₀ < 1) :
    ∀ᶠ r in 𝓝[>] r₀, ∀ x : Fin 4 → ℝ, x 1 = r → 0 < x 2 → x 2 < π →
      x ∈ morrisThorneDomain b
      ∧ requiredDensity G c (morrisThorneRedshiftMetric c Φ b) x
        + requiredRadialPressure G c (morrisThorneRedshiftMetric c Φ b) x / (c : ℝ) ^ 2 < 0
      ∧ ¬ NullEnergyCondition (Matrix.toBilin' (morrisThorneRedshiftMetric c Φ b x))
        (Matrix.toBilin' (requiredStressEnergy G c (morrisThorneRedshiftMetric c Φ b) x)) := by
  filter_upwards [eventually_lt_nhdsGT_throat hb hthroat hflare,
    eventually_redshift_lt_nhdsGT_throat hΦ hb hr₀ hthroat hflare, self_mem_nhdsWithin]
    with r hlt hneg hr
  intro x hx1 hx2 hx2'
  subst hx1
  have hmem : x ∈ morrisThorneDomain b := ⟨lt_trans hr₀ hr, hlt, hx2, hx2'⟩
  exact ⟨hmem, morrisThorneRedshift_density_add_radialPressure_neg hG hΦ hb hmem hneg,
    not_nullEnergyCondition_morrisThorneRedshift hG hΦ hb hmem hneg⟩

end Throat

end GeneralRelativity
