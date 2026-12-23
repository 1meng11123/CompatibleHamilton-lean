# Sharp thresholds for compatible Hamilton cycles · Lean 4

This project formalizes the two main theorems, the Dirac corollary, the finite-order formula, and the asymptotic corollary at the end of [main.tex](source/main.tex). Lean 4.32.0, Mathlib v4.32.0. The SHA-256 of the manuscript is `BE878D249B33CE2DA8D8FA87BC84B9AD2EF32770C695533B3FAF5296E90BF8B5`.

## Reading from the main theorems

[Sharp.full](Sharp/Complete.lean), for every real $1/2\le d<1$, simultaneously proves $\mu(d)=\mu_{\rm pc}(d)=f(d)$ and gives the construction excluding properly coloured spanning 2-factors. It only requires the two inequalities for the interval. `formula_all` in [Audit.lean](Audit.lean) writes the suprema of the two thresholds and the piecewise formula directly into the theorem type. The two-piece formula is

```math
f(d)=\begin{cases}
d-1/3 & 1/2\le d\le5/9,\\
(d+\sqrt{2d-1})/4 & 5/9<d<1.
\end{cases}
```

| Manuscript result | Checkable declaration |
|---|---|
| thm:main, thm:pc | [Sharp.full, Sharp.wins](Sharp/Complete.lean) and [formula_all](Audit.lean) |
| cor:dirac | [Sharp.dirac](Sharp/Complete.lean) gives the positive guarantee and, for every $m\ge1$, a failure example with $n=6m$. See also [endpoint_all, dirac_threshold](Audit.lean) |
| $1/2\le d\le5/9$ | [lower_range](Audit.lean) gives the two thresholds $d-1/3$ separately, using only the matching theorem below |
| prop:construction | [Sharp.weighted_explicit](Sharp/Rounding.lean), for $n\ge1$ and $(1-t_d-d)n>4$, gives an example whose maximum monochromatic degree is at most $f(d)n+24$. It rules out fractional transitions, hence also spanning 2-factors |
| prop:finite | [Sharp.finite_formula](Sharp/Finite.lean) applies for $n\ge12$, $n=3k+\ell$, $1\le\ell\le3$, $n\le2D$, and $9D\le5n$. ExactStar holds under the stated integer assumptions, with a failure example at the next integer |
| $B^*(6m,3m)=m-1$ | [Sharp.dirac_exact](Sharp/FiniteMath.lean), $m\ge1$ |
| Lines 905–913 and the limits in the introduction | [Sharp.relaxed, Sharp.finite_window, Sharp.mu_limit](Sharp/Results.lean) give four relaxed thresholds, bounds on the two integer maxima, and the limit as $d\uparrow1$, respectively |

[Window](Sharp/Sandwich.lean) expresses $o(n)$ as follows: for every $\epsilon>0$, every sufficiently large $n$ satisfies
$(f(d)-\epsilon)n\le B(n,D)\le B^*(n,D)\le f(d)n+24$, where $D=\lceil dn\rceil$. It also gives $B^*(n,D)\ge\lfloor nf(D/n)\rfloor-1$. The question at the end of the manuscript, whether the difference between the two integer maxima is bounded, remains open.

## External trust boundary

Apart from Lean's `propext`, `Classical.choice`, and `Quot.sound`, the source uses only two external axioms. The code contains no `sorry` or `admit`.

| Declaration | Reference and scope |
|---|---|
| [BDGL_1_6](Sharp/External.lean) | [Theorem 1.6 of Behague, Di Braccio, Granet, and Lo](https://arxiv.org/pdf/2603.21984), cited in manuscript lines 197–203. Used in the high-density case. The result requires $d>1/2$. |
| [PSou_2_2](Sharp/Nibble.lean) | The matching result of [Pikhurko and Sousa, Theorem 2.2](https://doi.org/10.1016/j.jctb.2007.03.002), cited in manuscript lines 475–478 (thm:nibble). We state the consequence used in the manuscript in the form where a covering error is given first, followed by a chosen positive tolerance and order threshold; the required scale $D$ is an integer. |

The two propositions left over from the previous version are proved by [dirac_absorption](Sharp/Usual.lean) and [exceptional](Sharp/Complete.lean), respectively. The old BDGL Lemma 6.1 input has been removed. `full_from_endpoint`, which takes two parameters, is kept as an assembly theorem; the final `full` already supplies both proofs. The axiom list alone does not rule out additional hypotheses in a theorem; its type must be inspected as well.

*Note.* The repository also contains the optional `Five` library (`Five.lean`, `Five/`), built with `lakefile.five.toml`; it lies outside the two-axiom statement above and additionally uses the external axiom `hypergeometric` in `Five/Containers.lean`.

## Correspondence between the proof and the manuscript

| Manuscript lines | Lean modules and scope |
|---|---|
| 183–234 | [Model](Sharp/Model.lean) uses finite simple graphs; a compatible Hamilton cycle is defined as a connected spanning subgraph in which every vertex has degree 2 and no forbidden pair occurs. Incompatibility is counted at each vertex for each incoming edge. |
| 260–314 | `Opt`, `Blocks`, `Arcs`, `Owners`, `Construction`, `StrongBlock`, `Rounding`, and `Threshold` give the minimum, the construction, the rounding, and the upper bound. |
| 318–469 | `Transitions`, `Dual`, `Perfect`, `Criterion`, `Hall`, `Table`, `Double`, `Counts`, `Clone`, and `Fractional` prove the fractional-transition equivalence criterion, the six counting classes, and the fractional corollaries. |
| 475–591 | `strict_covers` and `robust_covers` in [Packing](Sharp/Packing.lean), together with `Cross.balanced_covers` in [Balanced](Sharp/Balanced.lean), correspond to the three cases of prop:cover. The actual proofs use deterministic weight dispersion, path selection, and pruning. `Walk`, `Average`, `Sampling`, `Assembly`, and `Direct` additionally retain stationarity and some conditional reductions. |
| 592–752 | [Join](Sharp/Join.lean), [Absorb](Sharp/Absorb.lean), and [Prescribe](Sharp/Prescribe.lean) prove the connecting and absorbing versions needed for the main theorems. We set $\sigma=1/10$ throughout and replace random eight-tuple sampling by weighted selection. |
| 753–794 | [LargeAbsorb](Sharp/LargeAbsorb.lean), [Interior](Sharp/Interior.lean), and [Usual](Sharp/Usual.lean) handle the large-set case. The low-density case includes the endpoint, while the high-density case uses the external theorem directly. |
| 796–903 | [Dichotomy](Sharp/Dichotomy.lean), [SparseCut](Sharp/SparseCut.lean), [BalanceEdges](Sharp/BalanceEdges.lean), and [DenseCut](Sharp/DenseCut.lean) prove stability, the sparse cut, the balance lemma, and the nearly complete cut. |
| 905–957 | `Factor`, `NearlyRegular`, `FiniteUpper`, `FiniteMath`, `Parity`, `Finite`, `StarBounds`, `Sandwich`, `Relax`, and `Results` treat spanning factors, fractional obstructions, and finite-order conclusions. |

See [ProofGuide.md](ProofGuide.md) for details. This project covers the stated conclusions, with alternative routes for some proofs. It does not reproduce the manuscript's random walks, random sampling, and tail bounds line by line, nor does it separately prove the most general forms of the connecting and absorbing lemmas for all unused parameters.

## Verification

Run the following in the repository directory with Elan, Git, and the Lean toolchain installed. The first setup fetches the dependencies; the repository does not include a local `.lake` cache.

```powershell
elan toolchain install leanprover/lean4:v4.32.0
lake exe cache get
lake build
lake env lean Audit.lean
$env:LEAN_NUM_THREADS = '3'
lake env leanchecker -v Sharp
```

[Sharp.lean](Sharp.lean) is the entry point of the library. The [build log](work/build11.log), [theorem types and axioms](work/audit11.log), and [replay log](work/replay11.log) correspond to this version; lower-numbered logs reflect historical states. The `leanchecker` replay uses the same Lean kernel and does not replace independent mathematical review.

The repository contains `SHA256SUMS`. In the repository directory, run `python verify.py` (Python 3.10 or later, using only the standard library) to check file integrity, the latest snapshot, the list of replayed modules, and the recorded axiom dependencies. To recheck the proofs, run the Lean commands above.
