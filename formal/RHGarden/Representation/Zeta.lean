import RHGarden.SuzukiPointwise
import RHGarden.Representation.Positivity

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# The Riemann zeta function in the same shape

For curves over `𝔽_q` the pattern is: functional equation (symmetry, free)
plus a one-sided square-root bound (positivity, deep) gives the critical line.

For `ζ` the symmetry is Mathlib's `completedRiemannZeta_one_sub`. The Garden
already supplies a positivity statement equivalent to RH: positive
semidefiniteness of Suzuki's screw kernel (`riemannHypothesis_iff_screwKernelPSD`,
kernel checked). So `riemannHypothesis_iff_symmetry_and_positivity` puts RH in
the same "symmetry + positivity" form as `FrobeniusPair.onCriticalLine_iff`.

What it does not do: supply the positivity. Over `𝔽_q` that comes from the
geometry of the curve (Weil, Deligne, Bombieri–Stepanov). The screw kernel is
one RH-equivalent positivity; `ZetaOneSided.lean` gives the one that matches
the finite-field theorem line by line, a zero-free half-plane
(`ZetaHalfPlaneBound`). That is the form in which the community Lean
development of Alpöge's proof states its main theorem (`New.grh`), and
`formal-alpoge/` feeds it into the Garden through
`riemannHypothesis_of_symmetric_of_halfPlaneBound`.

There is no formal Davenport–Heilbronn counterexample here; the finite-field
`symmetry_does_not_force_critical_line` plays that role.
-/

noncomputable section

namespace RHGarden.Representation

/-- The two ingredients for `ζ`, in the Garden's vocabulary. -/
structure ZetaSymmetryAndPositivity : Prop where
  symmetry : ∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s
  positivity : KernelPSD riemannScrewKernel

/-- The symmetry half is unconditional. -/
theorem zeta_symmetry : ∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub

/-- **RH ⇔ symmetry + positivity**, the zeta analogue of
`FrobeniusPair.onCriticalLine_iff`. Since the symmetry is a theorem, the whole
content sits in the positivity. -/
theorem riemannHypothesis_iff_symmetry_and_positivity :
    RiemannHypothesis ↔ ZetaSymmetryAndPositivity := by
  constructor
  · intro hRH
    exact ⟨zeta_symmetry, riemannHypothesis_iff_screwKernelPSD.1 hRH⟩
  · intro h
    exact riemannHypothesis_iff_screwKernelPSD.2 h.positivity

end RHGarden.Representation
