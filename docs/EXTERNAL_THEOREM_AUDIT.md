# Audit of the Stevens--de Zeeuw input

## Published statement

Stevens and de Zeeuw, *An improved point-line incidence bound over arbitrary
fields*, Bulletin of the London Mathematical Society 49 (2017), Theorem 4,
prove the following Cartesian-product incidence estimate.

Let \(A,B\subseteq F\), with \(|A|=a\leq b=|B|\), and let \(L\) be a set of
\(n\) lines. Assume \(ab^2\leq n^3\). In positive characteristic \(p\), also
assume \(an\ll p^2\). Then

\[
I(A\times B,L)\ll a^{3/4}b^{1/2}n^{3/4}+n.
\]

Primary sources:

- [arXiv:1609.06284](https://arxiv.org/abs/1609.06284)
- [DOI: 10.1112/blms.12077](https://doi.org/10.1112/blms.12077)

## Substitution used in the manuscript

Set \(A=B=A_p\), \(a=b=m=|A_p|\), and \(n=m^2\).

1. The condition \(a\leq b\) holds with equality.
2. The condition \(ab^2\leq n^3\) becomes \(m^3\leq m^6\).
3. The characteristic condition \(an\ll p^2\) becomes \(m^3\ll p^2\).
4. The main term becomes
   \(m^{3/4}m^{1/2}(m^2)^{3/4}=m^{11/4}\).
5. The additive term \(m^2\) is absorbed by \(m^{11/4}\) for \(m\geq1\).
6. There are at most \(m^2\) distinct lines in the constructed family. It can
   be padded to exactly \(m^2\) distinct nonvertical affine lines because
   \(m\leq p-1\) and \(\mathbb F_p\) has \(p^2\) such lines.
7. Diagonal parameter pairs give the identity line and contribute at most
   \(m^2\). Every nonidentity line has multiplicity at most two; the latter
   fact is proved internally in Lean.

## Verdict

The cited theorem is stated correctly in the manuscript, and the substitution
used there satisfies its hypotheses. No missing size hypothesis or exponent
mismatch was found.
