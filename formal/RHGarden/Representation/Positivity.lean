import RHGarden.Representation.LData

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# Symmetry plus a one-sided square-root bound forces the critical line

`onCriticalLine_of_symmetric_of_bound` is the structural heart of the
programme. The functional equation pairs each eigenvalue `α` with `q / conj α`,
so an upper bound `‖α‖ ≤ √q` on every eigenvalue is automatically also a lower
bound. One-sided positivity plus symmetry gives equality, which is `Re s = 1/2`.

Where the one-sided bound comes from is the deep part. For a curve over `𝔽_q`
the point counts are `#C(𝔽_{qⁿ}) = qⁿ + 1 - pₙ` with `pₙ = Σ αⁿ`, so a
square-root bound on point counts over every extension is a bound on power
sums (`PowerSumBound`). Passing from power sums to individual eigenvalues is
`WeilBoundLemma`, an elementary but nontrivial statement about finitely many
complex numbers. It is recorded here as an explicit hypothesis, not proved and
not assumed as an axiom: it is the next formal target in this folder.
-/

noncomputable section

namespace RHGarden.Representation

namespace LData

/-- No eigenvalue is zero, i.e. the L-polynomial has full degree. -/
def NonzeroRoots (L : LData) : Prop :=
  ∀ α ∈ L.roots, α ≠ 0

/-- One-sided square-root bound on every eigenvalue. -/
def EigenvalueBound (L : LData) : Prop :=
  ∀ α ∈ L.roots, ‖α‖ ≤ Real.sqrt L.q

/-- Square-root bound on all power sums, i.e. on point counts over every
extension field. -/
def PowerSumBound (L : LData) (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖(L.roots.map (fun α => α ^ n)).sum‖ ≤ C * Real.sqrt L.q ^ n

theorem norm_q_div_conj (L : LData) (β : ℂ) :
    ‖(L.q : ℂ) / (starRingEnd ℂ) β‖ = L.q / ‖β‖ := by
  first
  | rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg L.q_pos.le]
  | simp [norm_div, abs_of_pos L.q_pos]

/-- **Symmetry + one-sided positivity ⇒ critical line.** -/
theorem onCriticalLine_of_symmetric_of_bound (L : LData) (hS : L.Symmetric)
    (hne : L.NonzeroRoots) (hle : L.EigenvalueBound) : L.OnCriticalLine := by
  intro α hα
  refine le_antisymm (hle α hα) ?_
  have hmem : α ∈ L.roots.map (fun α => (L.q : ℂ) / (starRingEnd ℂ) α) := by
    have hS' : L.roots.map (fun α => (L.q : ℂ) / (starRingEnd ℂ) α) = L.roots := hS
    rw [hS']; exact hα
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hmem
  have hβ0 : 0 < ‖β‖ := norm_pos_iff.2 (hne β hβ)
  rw [norm_q_div_conj]
  first
  | rw [le_div_iff₀ hβ0]
  | rw [le_div_iff hβ0]
  calc Real.sqrt L.q * ‖β‖ ≤ Real.sqrt L.q * Real.sqrt L.q :=
        mul_le_mul_of_nonneg_left (hle β hβ) (Real.sqrt_nonneg _)
    _ = L.q := Real.mul_self_sqrt L.q_pos.le

/-- The converse direction is trivial: on the critical line the bound holds. -/
theorem eigenvalueBound_of_onCriticalLine (L : LData) (h : L.OnCriticalLine) :
    L.EigenvalueBound :=
  fun α hα => (h α hα).le

/-- Under symmetry, the critical line is *equivalent* to the one-sided bound. -/
theorem onCriticalLine_iff_eigenvalueBound (L : LData) (hS : L.Symmetric)
    (hne : L.NonzeroRoots) : L.OnCriticalLine ↔ L.EigenvalueBound :=
  ⟨L.eigenvalueBound_of_onCriticalLine, L.onCriticalLine_of_symmetric_of_bound hS hne⟩

end LData

/-- Weil's lemma on power sums: a square-root bound on every power sum bounds
each eigenvalue. True for every finite multiset (the generating function
`Σ α T / (1 - α T)` must have no pole inside `|T| < 1/√q`). Stated, not
proved; used only as an explicit hypothesis below. -/
def WeilBoundLemma : Prop :=
  ∀ (L : LData) (C : ℝ), L.PowerSumBound C → L.EigenvalueBound

/-- The full finite-field pattern: functional equation, plus point-count
positivity over all extensions, plus Weil's lemma, gives the critical line. -/
theorem onCriticalLine_of_symmetric_of_powerSumBound (hW : WeilBoundLemma)
    (L : LData) (C : ℝ) (hS : L.Symmetric) (hne : L.NonzeroRoots)
    (hP : L.PowerSumBound C) : L.OnCriticalLine :=
  L.onCriticalLine_of_symmetric_of_bound hS hne (hW L C hP)

/-- Representation changes carry the one-sided bound across as well. -/
theorem RepresentationChange.eigenvalueBound_iff {X Y : Type*}
    {lx : X → LData} {ly : Y → LData} (f : RepresentationChange lx ly) (x : X) :
    (ly (f.toFun x)).EigenvalueBound ↔ (lx x).EigenvalueBound :=
  f.transfer LData.EigenvalueBound x

end RHGarden.Representation
