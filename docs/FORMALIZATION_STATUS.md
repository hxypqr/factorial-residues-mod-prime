# Formalization status and trust boundary

## Mechanically verified internal content

- The definition \(T_a(x)=a+a^2/x\), its inverse formula, and injectivity on
  nonzero inputs.
- The exact affine-linearization identity for \(T_b\circ T_a^{-1}\).
- The identity-line characterization in odd characteristic.
- The bound of two on the representation fiber of every nonidentity line.
- The factorial residue set in `ZMod p`, including exclusion of zero.
- The three-consecutive-factorial transition identity.
- Injectivity of \(n\mapsto(n!,(n+1)!)\) for \(0\leq n\leq p-3\).
- The lower bound `transitionCount A_p ≥ p - 2`.
- The finite Cauchy--Schwarz inequality and exact second-moment rearrangement.
- The injection from each transition-pair fiber into line incidences.
- The regrouping into the identity contribution plus twice the incidences of
  distinct nonidentity lines.
- The final exponent arithmetic in both branches of the characteristic-size
  case split.

## External input, intentionally not formalized

`StevensDeZeeuwWeightedCorollary p D K` is an explicit hypothesis. It is the
fourth-power, integer-constant specialization of Stevens--de Zeeuw Theorem 4
after taking \(X=Y=A_p\) and padding the distinct line set to
\(|A_p|^2\) lines.

No Lean `axiom` is declared for this input. The final theorem is conditional in
its type: a caller must supply the published incidence result.

## Final checked statement

The theorem
`factorialResidues_cleared_eight_fifteenths` proves

```text
(p - 2)^8 ≤ (K + D^4) * |A_p|^15
```

from `StevensDeZeeuwWeightedCorollary p D K`. Taking fifteenth roots gives the
paper's exponent \(8/15\), up to an absolute constant.

## Axiom audit

`AuditFactorialResidues.lean` reports only:

```text
propext, Classical.choice, Quot.sound
```

These are ordinary Lean/Mathlib foundational dependencies. There are no
`sorry`, `admit`, or project-defined axioms in the factorial-residue modules.
