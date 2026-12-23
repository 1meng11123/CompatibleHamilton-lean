# Compatible Hamilton Cycles — Lean 4 formalization

Lean 4 formalization of the paper *The sharp threshold for compatible Hamilton cycles in dense graphs*. The development formalizes the two main theorems, the Dirac corollary, the finite-order formula, and the asymptotic consequences.

## Toolchain

- Lean `4.32.0` (pinned in [`lean-toolchain`](lean-toolchain))
- Mathlib `v4.32.0` (pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json))

## Main results

- `Sharp.full` in [`Sharp/Complete.lean`](Sharp/Complete.lean): for `1/2 ≤ d < 1`, the threshold equals the piecewise function `f(d)`, and supplies the sharpness construction.
- `Sharp.dirac`: the Dirac corollary at `d = 1/2`, with sharpness examples.
- [`Audit.lean`](Audit.lean): checks the piecewise formula against the paper's branches and prints the axiom dependencies of the main declarations.

## Repository layout

- [`Sharp.lean`](Sharp.lean) — entry point of the main library; `Sharp/` contains its 88 modules.
- [`Sharp/Complete.lean`](Sharp/Complete.lean) — headline declarations `Sharp.full`, `Sharp.wins`, and `Sharp.dirac`.
- [`Audit.lean`](Audit.lean) — theorem types and axiom checks for the main results.
- [`Five.lean`](Five.lean) and `Five/` — optional library formalizing five auxiliary lemmas, built via [`lakefile.five.toml`](lakefile.five.toml).
- [`FiveCheck.lean`](FiveCheck.lean) — theorem types and axiom checks for the `Five` library.
- `lakefile.toml`, `lakefile.five.toml`, [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) — build configuration.

## Build and verify

Requires `elan`, Git, and network access for the initial Mathlib download.

```powershell
elan toolchain install leanprover/lean4:v4.32.0
lake exe cache get
lake build
lake env lean Audit.lean
$env:LEAN_NUM_THREADS = "3"
lake env leanchecker -v Sharp
```

For the optional `Five` library:

```powershell
lake -f lakefile.five.toml build
lake -f lakefile.five.toml env lean FiveCheck.lean
lake -f lakefile.five.toml env leanchecker -v Five
```

If Lake 5.0 (Lean 4.32) stalls while attempting to download automatic build caches from Reservoir, disable that feature with `--no-cache`, for example `lake --no-cache build`.

## Trust boundary

- The Lean sources contain no `sorry`, `admit`, `native_decide`, `unsafe`, or `implemented_by`.
- Beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), the main development uses two external axioms: `BDGL_1_6` in [`Sharp/External.lean`](Sharp/External.lean) and `PSou_2_2` in [`Sharp/Nibble.lean`](Sharp/Nibble.lean).
- `Sharp.full` and `Sharp.wins` depend on both external axioms; `Sharp.dirac` depends on `PSou_2_2`. [`Audit.lean`](Audit.lean) records the exact dependencies.
- The optional `Five` library additionally uses `hypergeometric` in [`Five/Containers.lean`](Five/Containers.lean), and uses `PSou_2_2` through `Sharp`.

## Verification status

The repository has been built with Lean 4.32.0 and Mathlib v4.32.0; `Audit.lean` passes, and `leanchecker -v Sharp` replays all 89 modules of the `Sharp` library.
