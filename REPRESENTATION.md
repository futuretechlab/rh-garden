# Representation change and the critical line

The motivating idea: an information-preserving change of representation, as in
Langlands and modularity (elliptic-curve point counts mod p, modular forms,
L-functions), should force zeros onto `Re s = 1/2`.

The formal layer in `formal/RHGarden/Representation/` makes the idea precise
and shows exactly where it needs one more ingredient.

| File | What is proved |
| --- | --- |
| `LData.lean` | L-data (weight `q`, eigenvalues), the functional-equation symmetry, the critical-line property, and `RepresentationChange`, which transfers any property in both directions. `‖q^s‖ = √q ↔ Re s = 1/2`. |
| `SymmetryAlone.lean` | `symmetry_does_not_force_critical_line`: the L-polynomial `1 - 3T + 2T²` is symmetric with an eigenvalue off the line. A representation change cannot create the property. |
| `Positivity.lean` | `onCriticalLine_of_symmetric_of_bound`: symmetry plus a one-sided bound `‖α‖ ≤ √q` gives `‖α‖ = √q`. The power-sum version is proved conditionally on `WeilBoundLemma`, stated as an explicit hypothesis. |
| `Hasse.lean` | For a degree-two pair, the critical line holds exactly when `a² ≤ 4q` (Hasse). Worked curve `y² = x³ + x + 1` over `𝔽₅`, with its 8 affine points counted by `decide`. |
| `Zeta.lean` | `RiemannHypothesis ↔` (Mathlib's functional equation) ∧ (the Garden's screw-kernel positivity). |
| `WeilBound.lean` | `weilBoundLemma`: a square-root bound on every power sum bounds every eigenvalue. So point counts within `C √qⁿ` over all extensions, plus the functional equation, give the critical line, with no hypothesis left (`onCriticalLine_of_symmetric_of_powerSumBound'`). |
| `ZetaOneSided.lean` | The zeta form of the one-sided bound, a zero-free half-plane `Re s > 1/2` (`‖q^s‖ ≤ √q ↔ Re s ≤ 1/2`). `riemannHypothesis_of_symmetric_of_halfPlaneBound` is the same reflection argument as for L-data, and `riemannHypothesis_iff_zetaHalfPlaneBound`. |

## Conclusions

1. Symmetry is free and is not enough.
2. Symmetry plus one-sided square-root positivity is enough, and the proof is
   short. The whole difficulty is the positivity.
3. For curves the positivity is Hasse's bound, which comes from geometry, not
   from the change of representation. Modularity then transports it.
4. For `ζ`, the Garden can state the positivity (screw-kernel PSD, or the
   half-plane bound) but has no source of its own for it. That is the same
   gap the Suzuki audits identify.
5. Alpöge's proof has the same shape. Its input is a one-sided square-root
   bound on prime sums (the analogue of point counts), its criterion turns
   that into a zero-free half-plane (the analogue of `weilBoundLemma`), and
   the functional equation finishes (the analogue of
   `onCriticalLine_of_symmetric_of_bound`). `formal-alpoge/` takes only the
   prime-sum bound from the community Lean development and derives RH through
   the Garden's theorem. It is not an independent proof: the positivity is
   Alpöge's.

## Not formalized

Point counting on `WeierstrassCurve` and Hasse's theorem itself (not in
Mathlib), modularity, and a Davenport–Heilbronn function. `gardenOfRH` is not
yet discharged from the community proof, because Zeta23 has no Lean
`v4.37` release.
Nothing here adds an axiom. Audit with `lake env lean AuditRepresentation.lean`.
