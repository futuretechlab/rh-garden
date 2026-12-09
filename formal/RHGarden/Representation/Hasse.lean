import RHGarden.Representation.Positivity
import RHGarden.Representation.SymmetryAlone
import Mathlib.Data.ZMod.Basic

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# The elliptic-curve instance: Hasse's bound is the Riemann hypothesis

For an elliptic curve `E / 𝔽_q` put `a = q + 1 - #E(𝔽_q)`. Its zeta function
has numerator `1 - aT + qT² = (1 - αT)(1 - βT)`. `FrobeniusPair` packages
`(q, a, α, β)` with `α + β = a` and `αβ = q`.

* `FrobeniusPair.symmetric`: real coefficients alone give the functional
  equation. This holds for every such pair, including off-line ones such as
  `symmetricOffLine` (`a = 3`, `q = 2`).
* `FrobeniusPair.onCriticalLine_iff`: the eigenvalues lie on `‖α‖ = √q`
  exactly when `a² ≤ 4q`, i.e. `|a| ≤ 2√q`. That is Hasse's theorem, so for
  curves the Riemann hypothesis *is* a square-root bound on one point count.
* `curve5`: the curve `y² = x³ + x + 1` over `𝔽₅`. Its 8 affine points are
  counted by `decide`, so `a = 5 + 1 - 9 = -3`, and its zeta zeros are on
  `Re s = 1/2`.

Mathlib has neither point counting on `WeierstrassCurve` over finite fields
nor Hasse's theorem, so the link "these eigenvalues are the Frobenius
eigenvalues of this curve" is the standard definition, not a Lean theorem.
Modularity, the representation change to a weight-two newform with the same
`a_p`, would be a `RepresentationChange` whose `preserves` field is exactly
the equality of `a_p`; nothing more is needed to transfer this result.
-/

noncomputable section

namespace RHGarden.Representation

/-- Degree-two L-data `1 - aT + qT²` with its eigenvalues. -/
structure FrobeniusPair where
  q : ℝ
  q_pos : 0 < q
  a : ℝ
  α : ℂ
  β : ℂ
  sum_eq : α + β = (a : ℂ)
  prod_eq : α * β = (q : ℂ)

namespace FrobeniusPair

variable (F : FrobeniusPair)

def toLData : LData := ⟨F.q, F.q_pos, {F.α, F.β}⟩

theorem α_ne_zero : F.α ≠ 0 := by
  intro h
  have := F.prod_eq
  rw [h, zero_mul] at this
  exact (Complex.ofReal_ne_zero.2 F.q_pos.ne') this.symm

theorem β_ne_zero : F.β ≠ 0 := by
  intro h
  have := F.prod_eq
  rw [h, mul_zero] at this
  exact (Complex.ofReal_ne_zero.2 F.q_pos.ne') this.symm

theorem nonzeroRoots : F.toLData.NonzeroRoots := by
  intro z hz
  simp only [toLData, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact F.α_ne_zero
  · exact F.β_ne_zero

/-- The quadratic has real coefficients, so `conj α` is `α` or `β`. -/
theorem conj_α_eq : (starRingEnd ℂ) F.α = F.α ∨ (starRingEnd ℂ) F.α = F.β := by
  have key : ∀ z : ℂ, (z - F.α) * (z - F.β) = z ^ 2 - (F.a : ℂ) * z + (F.q : ℂ) := by
    intro z; rw [← F.sum_eq, ← F.prod_eq]; ring
  have h0 : F.α ^ 2 - (F.a : ℂ) * F.α + (F.q : ℂ) = 0 := by
    rw [← key F.α]; ring
  have h1 : ((starRingEnd ℂ) F.α - F.α) * ((starRingEnd ℂ) F.α - F.β) = 0 := by
    rw [key]
    have := congrArg (starRingEnd ℂ) h0
    simpa [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal] using this
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

theorem conj_β_of_conj_α_eq_α (h : (starRingEnd ℂ) F.α = F.α) :
    (starRingEnd ℂ) F.β = F.β := by
  have hβ : F.β = (F.a : ℂ) - F.α := by rw [← F.sum_eq]; ring
  rw [hβ, map_sub, Complex.conj_ofReal, h]

/-- **Functional equation.** Every Frobenius pair is symmetric. -/
theorem symmetric : F.toLData.Symmetric := by
  simp only [LData.Symmetric, toLData]
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  have hq : (F.q : ℂ) = (starRingEnd ℂ) F.α * (starRingEnd ℂ) F.β := by
    rw [← map_mul, F.prod_eq, Complex.conj_ofReal]
  have hcα : (starRingEnd ℂ) F.α ≠ 0 := by
    rw [map_ne_zero]; exact F.α_ne_zero
  have hcβ : (starRingEnd ℂ) F.β ≠ 0 := by
    rw [map_ne_zero]; exact F.β_ne_zero
  have gα : (F.q : ℂ) / (starRingEnd ℂ) F.α = (starRingEnd ℂ) F.β := by
    rw [hq, mul_div_cancel_left₀ _ hcα]
  have gβ : (F.q : ℂ) / (starRingEnd ℂ) F.β = (starRingEnd ℂ) F.α := by
    rw [hq, mul_div_cancel_right₀ _ hcβ]
  rw [gα, gβ, ← Multiset.insert_eq_cons]
  rcases F.conj_α_eq with h | h
  · rw [h, F.conj_β_of_conj_α_eq_α h]
    exact Multiset.pair_comm F.β F.α
  · rw [h, ← h, Complex.conj_conj]

/-- When `conj α = β`, both eigenvalues have absolute value `√q`. -/
theorem norm_eq_sqrt_of_conj (h : (starRingEnd ℂ) F.α = F.β) :
    ‖F.α‖ = Real.sqrt F.q ∧ ‖F.β‖ = Real.sqrt F.q := by
  have hsq : ‖F.α‖ ^ 2 = F.q := by
    have h1 : F.α * (starRingEnd ℂ) F.α = ((‖F.α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h, F.prod_eq] at h1
    exact_mod_cast h1.symm
  have hα : ‖F.α‖ = Real.sqrt F.q := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hα, ?_⟩
  rw [← h, Complex.norm_conj, hα]

/-- **Hasse ⇔ RH for the curve.** -/
theorem onCriticalLine_iff : F.toLData.OnCriticalLine ↔ F.a ^ 2 ≤ 4 * F.q := by
  constructor
  · intro hL
    have hα : ‖F.α‖ = Real.sqrt F.q := hL F.α (by simp [toLData])
    have hβ : ‖F.β‖ = Real.sqrt F.q := hL F.β (by simp [toLData])
    have htri := norm_add_le F.α F.β
    rw [F.sum_eq, Complex.norm_real, Real.norm_eq_abs, hα, hβ] at htri
    have h1 : |F.a| ^ 2 ≤ (Real.sqrt F.q + Real.sqrt F.q) ^ 2 := by
      gcongr
    have h2 : (Real.sqrt F.q + Real.sqrt F.q) ^ 2 = 4 * F.q := by
      have := Real.sq_sqrt F.q_pos.le
      nlinarith
    rw [sq_abs] at h1
    linarith
  · intro hH
    have hconj : (starRingEnd ℂ) F.α = F.β := by
      rcases F.conj_α_eq with h | h
      · -- Both eigenvalues are real; the discriminant forces them equal.
        have hβr := F.conj_β_of_conj_α_eq_α h
        have hd : (F.α - F.β) ^ 2 = ((F.a ^ 2 - 4 * F.q : ℝ) : ℂ) := by
          push_cast
          rw [← F.sum_eq, ← F.prod_eq]; ring
        have hreal : (starRingEnd ℂ) (F.α - F.β) = F.α - F.β := by
          rw [map_sub, h, hβr]
        obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hreal
        rw [hr] at hd
        have hd' : r ^ 2 = F.a ^ 2 - 4 * F.q := by exact_mod_cast hd
        have hr2 : r ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg r)
        have hr0 : r = 0 := (pow_eq_zero_iff two_ne_zero).1 hr2
        have : F.α = F.β := by
          rw [hr0, Complex.ofReal_zero] at hr
          exact sub_eq_zero.1 hr
        rw [h, this]
      · exact h
    obtain ⟨hα, hβ⟩ := F.norm_eq_sqrt_of_conj hconj
    intro z hz
    simp only [toLData, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hα
    · exact hβ

end FrobeniusPair

/-- `symmetricOffLine` is a Frobenius pair (`a = 3`, `q = 2`) that violates
Hasse, which is why it is symmetric but off the line. -/
def offLinePair : FrobeniusPair where
  q := 2
  q_pos := by norm_num
  a := 3
  α := 1
  β := 2
  sum_eq := by push_cast; norm_num
  prod_eq := by push_cast; norm_num

theorem offLinePair_toLData : offLinePair.toLData = symmetricOffLine := rfl

theorem offLinePair_violates_hasse : ¬ offLinePair.a ^ 2 ≤ 4 * offLinePair.q := by
  simp only [offLinePair]; norm_num

/-! ### A checked curve over `𝔽₅` -/

/-- Affine points of `y² = x³ + x + 1` over `𝔽₅`. -/
def curve5AffinePoints : Finset (ZMod 5 × ZMod 5) :=
  Finset.univ.filter (fun p => p.2 ^ 2 = p.1 ^ 3 + p.1 + 1)

theorem curve5AffinePoints_card : curve5AffinePoints.card = 8 := by
  first
  | decide
  | rfl

/-- Trace of Frobenius: `a = q + 1 - #E(𝔽₅)`, counting the point at infinity. -/
theorem curve5_trace : (5 : ℤ) + 1 - ((curve5AffinePoints.card : ℤ) + 1) = -3 := by
  rw [curve5AffinePoints_card]; norm_num

/-- Frobenius eigenvalues `(-3 ± i√11) / 2` of the curve over `𝔽₅`. -/
def curve5 : FrobeniusPair where
  q := 5
  q_pos := by norm_num
  a := -3
  α := ⟨-3 / 2, Real.sqrt 11 / 2⟩
  β := ⟨-3 / 2, -(Real.sqrt 11 / 2)⟩
  sum_eq := by
    apply Complex.ext <;> simp <;> norm_num
  prod_eq := by
    have h11 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- The curve satisfies Hasse, `9 ≤ 20`. -/
theorem curve5_hasse : curve5.a ^ 2 ≤ 4 * curve5.q := by
  simp only [curve5]; norm_num

/-- **RH for `y² = x³ + x + 1` over `𝔽₅`.** -/
theorem curve5_onCriticalLine : curve5.toLData.OnCriticalLine :=
  curve5.onCriticalLine_iff.2 curve5_hasse

end RHGarden.Representation
