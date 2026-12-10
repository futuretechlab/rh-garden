# Alpöge bridge (Lean v4.37.0-rc1)

This package connects the community Lean development of Alpöge's proof,
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `b658792497a90b549d198a41154a073a0ebd3b08`, Lean `v4.37.0-rc1`,
Mathlib `31ce06e`), to the Garden's representation-change layer.

It is a separate package because the rest of the Garden (`../formal`) is
pinned to Lean `v4.33.0-rc2` through Zeta23. Only Garden modules whose
imports stay inside Mathlib are compiled here: `Xi`, `ZetaZeros`,
`CriticalLine` and `Representation/*` except `Zeta.lean`.

## What it proves

`RHGardenAlpoge/Bridge.lean`:

| Declaration | Content |
| --- | --- |
| `AlpogePrimeSumBound`, `alpogePrimeSumBound_holds` | Alpöge's square-root bound on prime sums, restated and taken from `New.eventually_primeRemainder_le_mul_rpow`. |
| `New.grh_of_primeSumBound` | Alpöge's criterion with that bound as a hypothesis (the body of `New.grh`). |
| `zetaHalfPlaneBound` | The Garden's `ZetaHalfPlaneBound`: `ζ(s) ≠ 0` for `Re s > 1/2`, `s ≠ 1`. |
| `riemannHypothesis_via_representation_route` | `RiemannHypothesis` from the functional equation plus that bound, by the Garden's `riemannHypothesis_of_symmetric_of_halfPlaneBound`. The community `riemannHypothesis` is not used. |
| `xiRiemannHypothesis`, `xiTZerosReal` | Garden targets discharged. |

None of this is an independent proof of RH. The positivity comes from
Alpöge's argument, and the result is as trustworthy as that development:
kernel-checked, not refereed.

Not yet discharged: `RHGarden.gardenOfRH` (screw-kernel positivity and the
Suzuki targets). Those files import Zeta23, which has no `v4.37` release.

## Build (Windows)

Needs Python 3.11+ and curl 7.71+ (Windows 10 and 11 ship a recent curl). The
first step downloads the published caches of Mathlib, Tau Ceti and the
community project into `vendor/`, a few GB. Building that project from
source instead takes many hours.

The commands below use `;` and work in PowerShell and Nushell. Run them from
the repository root.

```
cd formal-alpoge ; git clone https://github.com/leanprover-community/riemann-hypothesis vendor/riemann-hypothesis
cd vendor/riemann-hypothesis ; git checkout b658792497a90b549d198a41154a073a0ebd3b08 ; lake exe cache get ; cd ../..
lake build
lake env lean Audit.lean
```

`lake exe cache get` ends with `lake build --no-build` inside the clone, which
must report that nothing needs compiling. After that, `lake build` here should
compile only the seven Garden files and `Bridge.lean`. `lakefile.toml` points
`packagesDir` at the clone's packages, so Lake reuses its Mathlib and Tau Ceti
builds. If Lake instead starts rebuilding Mathlib or `New.*` files, stop it
and report the first lines of its output.

Every line of `Audit.lean` should print
`[propext, Classical.choice, Quot.sound]`.
