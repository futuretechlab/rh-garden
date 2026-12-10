import RHGarden.CriticalLine
import RHGarden.Representation.Positivity

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# The zeta case of "symmetry plus a one-sided bound"

`Positivity.lean` proves, for finite L-data, that the functional equation plus
the one-sided bound `‖α‖ ≤ √q` forces `‖α‖ = √q`. Under `α = q^s` the bound
`‖α‖ ≤ √q` is `Re s ≤ 1/2` (`norm_cpow_le_sqrt_iff_re_le_half`). So the zeta
analogue of `LData.EigenvalueBound` is a zero-free right half-plane:

* `ZetaHalfPlaneBound`: `ζ(s) ≠ 0` for `Re s > 1/2`, `s ≠ 1`.
* `riemannHypothesis_of_symmetric_of_halfPlaneBound`: the functional equation
  `ξ(1 - s) = ξ(s)` plus `ZetaHalfPlaneBound` gives Mathlib's
  `RiemannHypothesis`. This is the same two-line argument as
  `LData.onCriticalLine_of_symmetric_of_bound`: reflection turns the one-sided
  bound into its mirror image.
* `riemannHypothesis_iff_zetaHalfPlaneBound`: since the symmetry is a
  theorem (`riemannXi_one_sub`), RH is exactly the one-sided bound.

Every statement here is either an implication or an equivalence. Nothing in
this file proves `ZetaHalfPlaneBound`. The Alpöge bridge in
`formal-alpoge/` supplies it from the community Lean development, whose
headline theorem `New.grh` has this half-plane form.
-/

noncomputable section

open Complex

namespace RHGarden.Representation

/-- The dictionary entry: for `q > 1`, `‖q^s‖ ≤ √q` exactly when `Re s ≤ 1/2`.
The one-sided eigenvalue bound is a zero-free right half-plane. -/
theorem norm_cpow_le_sqrt_iff_re_le_half {q : ℝ} (hq : 1 < q) (s : ℂ) :
    ‖(q : ℂ) ^ s‖ ≤ Real.sqrt q ↔ s.re ≤ 1 / 2 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_left_iff hq

/-- One-sided bound for `ζ`: no zero to the right of the critical line. -/
def ZetaHalfPlaneBound : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- The same bound for the entire function `ξ`. -/
def XiHalfPlaneBound : Prop :=
  ∀ s : ℂ, riemannXi s = 0 → s.re ≤ 1 / 2

theorem xiHalfPlaneBound_of_zetaHalfPlaneBound (h : ZetaHalfPlaneBound) :
    XiHalfPlaneBound := by
  intro s hs
  by_contra hlt
  push_neg at hlt
  have hz := isNontrivialZetaZero_of_riemannXi_eq_zero hs
  exact h s hlt hz.2.2 hz.1

theorem zetaHalfPlaneBound_of_xiHalfPlaneBound (h : XiHalfPlaneBound) :
    ZetaHalfPlaneBound := by
  intro s hs hs1 hz
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    norm_num [Complex.mul_re] at hs <;> linarith
  have hle := h s (riemannXi_eq_zero_of_nontrivial_riemannZeta_zero hz htriv hs1)
  linarith

theorem zetaHalfPlaneBound_iff_xiHalfPlaneBound :
    ZetaHalfPlaneBound ↔ XiHalfPlaneBound :=
  ⟨xiHalfPlaneBound_of_zetaHalfPlaneBound, zetaHalfPlaneBound_of_xiHalfPlaneBound⟩

/-- **Symmetry + one-sided bound ⇒ critical line**, for `ξ`. The symmetry is
taken as a hypothesis so the shape matches the finite-field theorem. -/
theorem xiRiemannHypothesis_of_symmetric_of_bound
    (hS : ∀ s : ℂ, riemannXi (1 - s) = riemannXi s) (hB : XiHalfPlaneBound) :
    XiRiemannHypothesis := by
  intro s hs
  refine le_antisymm (hB s hs) ?_
  have h1 : riemannXi (1 - s) = 0 := by rw [hS, hs]
  have h2 := hB (1 - s) h1
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith

/-- **Symmetry + one-sided bound ⇒ RH**, the zeta analogue of
`LData.onCriticalLine_of_symmetric_of_bound`. -/
theorem riemannHypothesis_of_symmetric_of_halfPlaneBound
    (hS : ∀ s : ℂ, riemannXi (1 - s) = riemannXi s) (hB : ZetaHalfPlaneBound) :
    RiemannHypothesis :=
  riemannHypothesis_iff_xiRiemannHypothesis.2
    (xiRiemannHypothesis_of_symmetric_of_bound hS (xiHalfPlaneBound_of_zetaHalfPlaneBound hB))

/-- Since the functional equation is a theorem, RH is exactly the one-sided
bound, as `onCriticalLine_iff_eigenvalueBound` is for symmetric L-data. -/
theorem riemannHypothesis_iff_zetaHalfPlaneBound :
    RiemannHypothesis ↔ ZetaHalfPlaneBound := by
  constructor
  · intro hRH
    apply zetaHalfPlaneBound_of_xiHalfPlaneBound
    intro s hs
    exact (riemannHypothesis_iff_xiRiemannHypothesis.1 hRH s hs).le
  · exact riemannHypothesis_of_symmetric_of_halfPlaneBound riemannXi_one_sub

end RHGarden.Representation
