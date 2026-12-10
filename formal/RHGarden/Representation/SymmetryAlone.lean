import RHGarden.Representation.LData

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# Symmetry alone does not force the critical line

The finite-field analogue of the Davenport–Heilbronn phenomenon.

The polynomial `1 - 3T + 2T² = (1 - T)(1 - 2T)` has weight `q = 2` and
eigenvalues `{1, 2}`. The map `α ↦ 2 / conj α` swaps them, so it satisfies the
same functional equation as the zeta function of a genus-one curve over `𝔽₂`.
Yet `‖1‖ = 1 ≠ √2`: under `T = 2^{-s}` the eigenvalue `1` gives a zero at
`s = 0`, off `Re s = 1/2`.

Here `|a| = 3 > 2√2`, so the Hasse bound fails. No elliptic curve over `𝔽₂` has
this L-polynomial: it would have `2 + 1 - 3 = 0` points, but every Weierstrass
curve has its point at infinity. A representation change can only transport a
critical-line property that is already there; the positivity has to come from
somewhere else.
-/

noncomputable section

namespace RHGarden.Representation

/-- Eigenvalues `{1, 2}` with weight `2`: the L-polynomial `1 - 3T + 2T²`. -/
def symmetricOffLine : LData := ⟨2, by norm_num, {1, 2}⟩

theorem symmetricOffLine_symmetric : symmetricOffLine.Symmetric := by
  simp only [LData.Symmetric, symmetricOffLine]
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  have h1 : ((2 : ℝ) : ℂ) / (starRingEnd ℂ) 1 = 2 := by simp
  have h2 : ((2 : ℝ) : ℂ) / (starRingEnd ℂ) 2 = 1 := by
    rw [map_ofNat]; push_cast; norm_num
  rw [h1, h2]
  exact Multiset.pair_comm 2 1

theorem symmetricOffLine_not_onCriticalLine : ¬ symmetricOffLine.OnCriticalLine := by
  intro h
  have h1 : ‖(1 : ℂ)‖ = Real.sqrt 2 :=
    h 1 (by simp [symmetricOffLine])
  rw [norm_one] at h1
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← h1] at h2
  norm_num at h2

/-- **Symmetry alone fails.** There is L-data with the functional-equation
symmetry whose eigenvalues are off the critical circle. -/
theorem symmetry_does_not_force_critical_line :
    ∃ L : LData, L.Symmetric ∧ ¬ L.OnCriticalLine :=
  ⟨symmetricOffLine, symmetricOffLine_symmetric, symmetricOffLine_not_onCriticalLine⟩

/-- So no representation change can supply the missing ingredient by itself:
mapping into a class of objects is useless unless that class already satisfies
the critical-line property. -/
theorem representationChange_not_sufficient :
    ¬ ∀ L : LData, L.Symmetric → L.OnCriticalLine := by
  intro h
  exact symmetricOffLine_not_onCriticalLine (h _ symmetricOffLine_symmetric)

end RHGarden.Representation
