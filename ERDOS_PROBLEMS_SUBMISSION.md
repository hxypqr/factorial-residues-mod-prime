# Draft submission for Erdős Problem #478

The following text is intended to be pasted into the Erdős Problems proof-claim
or discussion form after the author has personally checked the manuscript and
the site's current rules.

---

A **partial** result claimed by Xiyu Hu (胡锡宇), with assistance from
OpenAI's ChatGPT/Codex.

**Summary:** Erdős Problem #478 remains open. For a prime \(p\), let
\[
A_p=\{k!\pmod p:1\leq k<p\}.
\]
This note proves
\[
|A_p|\gg p^{8/15},
\]
improving the exponent beyond the elementary square-root lower bound. It does
not prove positive density and does not establish the conjectured asymptotic
\(|A_p|\sim(1-1/e)p\).

The main idea is to use three consecutive factorials and the identity
\[
(n+2)!=(n+1)!+\frac{((n+1)!)^2}{n!}
\]
in \(\mathbb F_p\). With \(T_a(x)=a+a^2/x\), the factorial sequence supplies at
least \(p-2\) transitions inside \(A_p\). After Cauchy--Schwarz, the maps
\(T_b\circ T_a^{-1}\) are affine lines. Each nonidentity line has multiplicity
at most two, and the Cartesian-product incidence theorem of Stevens and de
Zeeuw then yields the exponent \(8/15\).

**Notes:** AI assistance is disclosed in the manuscript and repository. A
partial Lean 4 formalization is included. It mechanically verifies the
internal factorial-transition, algebraic, line-multiplicity, finite-counting,
incidence-aggregation, and exponent arguments. The published
Stevens--de Zeeuw incidence theorem remains an explicit external hypothesis,
so the Lean development is not yet a fully closed formal proof. An arXiv
submission is planned, and the repository will be updated with the arXiv link.

| [External link to proof](https://github.com/hxypqr/factorial-residues-mod-prime) |

---

Direct PDF link:

<https://github.com/hxypqr/factorial-residues-mod-prime/blob/main/paper/hu_factorial_residues.pdf>
