# A Super-Square-Root Lower Bound for Factorial Residues Modulo a Prime

**Author:** Xiyu Hu (胡锡宇)

For a prime \(p\), let

\[
A_p=\{k!\pmod p:1\leq k<p\}.
\]

The paper proves

\[
|A_p|\gg p^{8/15}.
\]

This improves the exponent in the elementary square-root lower bound for the
number of distinct factorial residues modulo a prime.

## Relation to Erdős Problem #478

[Erdős Problem #478](https://www.erdosproblems.com/478) asks whether

\[
|A_p|\sim (1-1/e)p.
\]

That problem remains open. The result in this repository is partial progress:
it gives a super-square-root lower bound, but it does not establish positive
density or the conjectured asymptotic formula.

## Paper

- [PDF](paper/hu_factorial_residues.pdf)
- [LaTeX source](paper/hu_factorial_residues.tex)

An arXiv submission is planned. This repository will be updated with the arXiv
identifier and link after submission.

## Proof idea

Three consecutive factorials satisfy

\[
(n+2)!=(n+1)!+\frac{((n+1)!)^2}{n!}
\]

in \(\mathbb F_p\). Writing

\[
T_a(x)=a+\frac{a^2}{x},
\]

the proof obtains at least \(p-2\) factorial transitions inside \(A_p\).
After Cauchy--Schwarz, the compositions \(T_b\circ T_a^{-1}\) become affine
lines. A multiplicity-two calculation and a Cartesian-product point-line
incidence theorem of Stevens and de Zeeuw then give the exponent \(8/15\).

## Lean 4 formalization

The `lean/` directory contains a checked formalization of the internal
factorial, algebraic, multiplicity, counting, aggregation, and exponent
arguments.

The published Stevens--de Zeeuw incidence theorem is deliberately left as an
explicit hypothesis named `StevensDeZeeuwWeightedCorollary`. Therefore this is
a **partial formalization**, not a fully closed Lean proof of the paper.

The final checked theorem has the root-free form

```text
(p - 2)^8 ≤ (K + D^4) * |A_p|^15,
```

conditional on that external incidence input. No project-defined axiom,
`sorry`, or `admit` is used.

To verify with Lean 4.29.0 and Mathlib 4.29.0:

```powershell
cd lean
lake build MerelyTrue.FactorialResidues
lake env lean AuditFactorialResidues.lean
```

See:

- [Formalization status](docs/FORMALIZATION_STATUS.md)
- [External theorem audit](docs/EXTERNAL_THEOREM_AUDIT.md)
- [Verification record](docs/VERIFICATION.md)
- [Erdős Problems submission draft](ERDOS_PROBLEMS_SUBMISSION.md)

## AI assistance disclosure

OpenAI's ChatGPT/Codex assisted with exploratory proof development, algebraic
and literature checks, exposition, LaTeX preparation, and the Lean
formalization. The AI system is not an author. Xiyu Hu is the sole author and
assumes responsibility for the mathematical content.

## Licensing

The Lean project includes its software license at
[`lean/LICENSE`](lean/LICENSE). No separate reuse license is granted here for
the manuscript.
