import Main
import New.Reduction.OneSidedBound
import New.Reduction.Zeros.Criterion
import RHGarden.CriticalLine
import RHGarden.Representation.ZetaOneSided
import RHGarden.Representation.WeilBound

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# Alpöge's one-sided bound, fed into the representation-change framework

The community Lean development of Alpöge's proof
(leanprover-community/riemann-hypothesis) has the same three-step shape as
the Garden's finite-field theorem:

| finite field (`RHGarden.Representation`) | Alpöge (`New`) |
| --- | --- |
| point counts: `‖Σ αⁿ‖ ≤ C √qⁿ` (`PowerSumBound`) | prime sums: `R(y) ≤ C y^(-1/2+ε)` (`eventually_primeRemainder_le_mul_rpow`) |
| `weilBoundLemma`: power sums ⇒ each `‖α‖ ≤ √q` | `LFunction_ne_zero_of_primeRemainder_le`: prime sums ⇒ no zero in `Re s > 1/2` |
| `onCriticalLine_of_symmetric_of_bound` | `New.zeta_zeros_on_line` (functional equation) |

This file takes only the first column's analogue from Alpöge, the square-root
bound on prime sums (`AlpogePrimeSumBound`), passes it through Alpöge's
criterion to the Garden's `ZetaHalfPlaneBound`, and then derives
`RiemannHypothesis` with the Garden's own reflection theorem
`riemannHypothesis_of_symmetric_of_halfPlaneBound`, not with the community
project's `riemannHypothesis`.

Trust: the result is exactly as trustworthy as the community project. Nothing
here is an independent proof of RH. The proof is kernel-checked but, as of
December 2026, not refereed.
-/

noncomputable section

open DirichletCharacter Filter Finset Real ZMod

namespace RHGarden.Alpoge

/-- Alpöge's square-root bound on weighted prime sums `≡ 1 mod q₀`: the
analogue of point counts within `C √qⁿ` of `qⁿ + 1`. -/
def AlpogePrimeSumBound : Prop :=
  ∀ (q₀ : ℕ) [NeZero q₀], 18480 ∣ q₀ →
    ∀ (d : ℕ) [Fact d.Prime], d ≡ q₀ / 2 - 1 [MOD q₀] →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ y : ℝ in atTop,
          New.primeRemainder d q₀ y ≤ (128 * q₀.totient + 32) * y ^ (-1 / 2 + ε)

/-- The bound, as proved in the community development. -/
theorem alpogePrimeSumBound_holds : AlpogePrimeSumBound := by
  intro q₀ _ hq₀ d _ hd ε hε
  exact New.eventually_primeRemainder_le_mul_rpow hq₀ hd hε

end RHGarden.Alpoge

namespace New

/-- Alpöge's criterion with the prime-sum bound as a hypothesis. The proof is
`New.grh` from `New/Reduction/OneSidedBound.lean`, with its call to
`eventually_primeRemainder_le_mul_rpow` replaced by the hypothesis. -/
theorem grh_of_primeSumBound (hbound : RHGarden.Alpoge.AlpogePrimeSumBound) :
    DirichletLNonvanishingRightOfHalf := by
  intro q _ χ ρ hρ h_pole
  obtain rfl | hρ_ne := eq_or_ne ρ 1
  · exact χ.LFunction_ne_zero_of_one_le_re h_pole le_rfl
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, d₀ + 1 = 9240 * q := ⟨9240 * q - 1, by omega⟩
  have hd₀_cop : d₀.Coprime (18480 * q) := by
    have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have h_eq : 18480 * q = 2 * (d₀ + 1) := by omega
    rw [h_eq]
    exact h_two.mul_right (by simp)
  have h_criterion_bound (d : Nat.Primes) (hd : (d : ℕ) ≡ d₀ [MOD 18480 * q]) :
      ∃ A : ℝ, ∀ᶠ x : ℝ in atTop, primeRemainder d (18480 * q) x ≤ A * x ^ (β - 1) := by
    refine ⟨128 * (18480 * q).totient + 32, ?_⟩
    have hd₀_eq : d₀ = 18480 * q / 2 - 1 := by omega
    have h_criterion_exponent : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [hd₀_eq] at hd
    rw [h_criterion_exponent]
    exact hbound (18480 * q) (dvd_mul_right 18480 q) d hd (β - 1 / 2) (sub_pos.2 hβ)
  have h_induced_nonvanishing : (χ.changeLevel (dvd_mul_left q 18480)).LFunction ρ ≠ 0 :=
    LFunction_ne_zero_of_primeRemainder_le (by omega) (by omega) hd₀_cop hβ
      h_criterion_bound _ hρ_ne hβρ
  rw [LFunction_changeLevel _ χ h_pole] at h_induced_nonvanishing
  exact left_ne_zero_of_mul h_induced_nonvanishing

end New

namespace RHGarden.Alpoge

open RHGarden.Representation

/-- Alpöge's criterion, specialised to `ζ` (the character mod `1`), lands in
the Garden's one-sided bound. -/
theorem zetaHalfPlaneBound_of_primeSumBound (h : AlpogePrimeSumBound) :
    ZetaHalfPlaneBound := by
  intro s hs hs1
  have hL := New.grh_of_primeSumBound h 1 1 s hs (Or.inr hs1)
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hL

/-- The one-sided bound for `ζ`, from Alpöge's prime-sum bound. -/
theorem zetaHalfPlaneBound : ZetaHalfPlaneBound :=
  zetaHalfPlaneBound_of_primeSumBound alpogePrimeSumBound_holds

/-- **RH through the representation-change route**: Mathlib's functional
equation for `ξ` plus Alpöge's one-sided bound, combined by the Garden's
`riemannHypothesis_of_symmetric_of_halfPlaneBound`. -/
theorem riemannHypothesis_via_representation_route : RiemannHypothesis :=
  riemannHypothesis_of_symmetric_of_halfPlaneBound riemannXi_one_sub zetaHalfPlaneBound

/-- The Garden's xi formulations, discharged. -/
theorem xiRiemannHypothesis : XiRiemannHypothesis :=
  riemannHypothesis_iff_xiRiemannHypothesis.1 riemannHypothesis_via_representation_route

theorem xiTZerosReal : XiTZerosReal :=
  riemannHypothesis_iff_XiTZerosReal.1 riemannHypothesis_via_representation_route

/-- The community project's headline theorem and the Garden route prove the
same Mathlib proposition. -/
theorem agrees_with_community_statement :
    (riemannHypothesis : RiemannHypothesis) = riemannHypothesis_via_representation_route :=
  rfl

end RHGarden.Alpoge
