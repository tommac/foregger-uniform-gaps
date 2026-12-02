# Two sharp gaps in Foregger's permanent inequality

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24763193.svg)](https://doi.org/10.5281/zenodo.24763193)

## Abstract

Foregger's conjecture, proved by Lavi in 2026, says that a nearly decomposable doubly stochastic matrix $A$ of order $n\ge2$ has $\operatorname{per} A\ge 2^{1-n}$, with equality only for $\frac12(I+P)$, $P$ the permutation matrix of an $n$-cycle, up to permutations of rows and columns. Such a matrix has at least $2n$ positive entries, and exactly $2n$ only when its bipartite graph is a single cycle. We show that the bound improves twice, uniformly in $n$, as entries are added. If $A$ has at least $2n+1$ positive entries, then $\operatorname{per} A \ge \frac{32}{27}\,2^{1-n}$, and if it has at least $2n+2$, then $\operatorname{per} A \ge \gamma\,2^{1-n},\qquad \gamma=1.29283\ldots$, where $\gamma$ is the real root of $16z^3-317z^2+13056z-16384$. Both constants are best possible, and in each case equality holds for exactly one matrix up to permutations of rows and columns, of order $4$ and of order $6$. Consequently the normalized minima $\rho(D)=2^{n-1}\min\operatorname{per}$ over the nearly decomposable zero patterns $D$ take, below $\gamma$, only the value $1$, on cycles, and values on theta graphs; the smallest values above $1$ are $32/27<\theta_5<\theta_6$, each attained by one theta graph, and every other pattern that is not a cycle has $\rho(D)\ge 8192/6561$. The proofs strengthen the induction hypothesis in Lavi's argument and add a few short lemmas; the last statement also uses certified numerical bounds on four small faces. The two inequalities, the equality case of the first and the sharpness of the second are formally verified in Lean 4. For $n\le13$ the three inequalities are confirmed by a certified computation that does not use Lavi's proof, the second one with $1.2928$ in place of $\gamma$.

## What was done

- Two theorems, proved by running the induction of Lavi's proof of Foregger's conjecture with stronger hypotheses: at least 2n+1 positive entries give per A >= (32/27) 2^(1-n), and at least 2n+2 give per A >= gamma 2^(1-n), gamma = 1.2928.... Each constant is attained by exactly one matrix up to permutations of rows and columns, of order 4 and of order 6.
- The new ingredients: a contraction removes exactly two positions; a sharp estimate for cores of order two; an improved bound for cores without tight cuts; the remainder of a tight cut always has at least 2n+2 positions; and, for the equality cases, a lemma saying that a minimizer whose contraction is again a minimizer has both of its entries on the contracted line equal to 1/2.
- A Lean 4 formalization (`anc/lean/`, about 2,950 lines, on top of the Lean formalization of Lavi's proof): both inequalities, the equality case of the first and the sharpness of the second. It uses only the three standard axioms of Lean, confirmed by an axiom audit and by an independent type checker.
- The smallest values of rho(D) = 2^(n-1) min per over zero patterns D: below gamma only cycles and theta graphs occur, and the three smallest values after 1 are 32/27 < 1.22724... < 1.24654.... This part uses certified numerical bounds on four small faces (`anc/run_theta_checks.sh`).
- A confirmation for n <= 13 that does not use Lavi's proof: all 13,267 floor supports other than the smallest theta graph are certified at the targets 32/27, 8192/6561 and 1.2928 (`anc/gap-n13-output.txt`, `anc/gap2-n13-output.txt`).

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | The paper (14 pages) |
| [`paper.tex`](paper.tex) | Its LaTeX source |
| [`anc/lean/`](anc/lean/) | The Lean 4 formalization of the two gap theorems (Lean and Mathlib 4.35.0), with an axiom audit and an independent kernel check; see `anc/lean/README.md`. |
| [`anc/`](anc/) | Exact checks on theta graphs, the certified branch-and-bound program, and the outputs of the confirmation for n <= 13. `anc/README.md` says what each file does. |

## Citing this paper

```bibtex
@misc{maciejewski2026gaps,
  author = {Maciejewski, Tom},
  title  = {Two sharp gaps in {Foregger}'s permanent inequality},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.24763193},
}
```

## Status

This is a preprint and has not been peer reviewed. If you find an error, please open an issue.

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code in `anc/` is under the [MIT License](LICENSE-CODE).
