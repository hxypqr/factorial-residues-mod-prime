# Verification record

Verification date: 2026-07-23

Environment:

- Lean: `leanprover/lean4:v4.29.0`
- Mathlib: `v4.29.0`

Commands:

```powershell
cd lean
lake build MerelyTrue.FactorialResidues
lake env lean AuditFactorialResidues.lean
```

Expected audit output:

```text
propext, Classical.choice, Quot.sound
```

The first command compiles the six factorial-residue modules and their
aggregating import. The second checks the final theorem's axiom dependencies.
