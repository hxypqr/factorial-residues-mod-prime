import MerelyTrue.FactorialResidues.IncidenceAggregation

/-!
# Conditional assembly of the `8/15` exponent

The only unformalized mathematical input is packaged by
`StevensDeZeeuwWeightedCorollary`.  It is the cleared-denominator, fourth-power
specialization of Stevens--de Zeeuw Theorem 4 after:

* taking `X = Y = A` and `N = |A|^2`;
* enlarging the distinct line set to exactly `|A|^2` lines.

No axiom is declared: the final theorem accepts this published input explicitly.
-/

namespace MerelyTrue.FactorialResidues

/-- Cleared-power form of the one external incidence-geometric call.

`D * m^3 ≤ p^2` is the characteristic restriction `m^3 ≤ c₀ p^2`, with
an integer denominator absorbed into `D`.  The conclusion is equivalent, up to
an absolute constant `K`, to the paper's bound `m^2 + 2 I ≪ m^(11/4)`. -/
def StevensDeZeeuwWeightedCorollary (p D K : ℕ) [Fact p.Prime] : Prop :=
  D * (factorialResidues p).card ^ 3 ≤ p ^ 2 →
    ((factorialResidues p).card ^ 2 +
        2 * distinctLineIncidence (factorialResidues p)) ^ 4 ≤
      K * (factorialResidues p).card ^ 11

/-- The main theorem in a root-free form: `(p-2)^8 ≪ |A_p|^15`.

Taking fifteenth roots gives `|A_p| ≫ p^(8/15)`.  The harmless `p-2`
is exactly what Lemma 3.1 supplies; replacing it by `p` only changes the
absolute constant for finitely many small primes. -/
theorem factorialResidues_cleared_eight_fifteenths
    {p D K : ℕ} [hp : Fact p.Prime]
    (hSdZ : StevensDeZeeuwWeightedCorollary p D K) :
    (p - 2) ^ 8 ≤
      (K + D ^ 4) * (factorialResidues p).card ^ 15 := by
  let A : Finset (ZMod p) := factorialResidues p
  let m : ℕ := A.card
  let N : ℕ := transitionCount A
  let W : ℕ := weightedLineIncidence A
  by_cases hpTwo : p = 2
  · subst p
    norm_num
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    exact hpTwo (Nat.le_antisymm hple hp.out.two_le)
  have hA : ∀ x ∈ A, x ≠ 0 := by
    intro x hx hx0
    apply factorialResidues_zero_not_mem hp.out
    simpa [A, hx0] using hx
  have hN : p - 2 ≤ N := by
    simpa [A, N] using (transitionCount_factorialResidues_ge (p := p))
  have hCS : N ^ 2 ≤ m * W := by
    simpa [A, m, N, W] using
      (transitionCount_sq_le_card_mul_weightedLineIncidence hA)
  have hAn : A.Nonempty := by
    refine ⟨((0 : ℕ).factorial : ZMod p), ?_⟩
    apply factorial_mem_factorialResidues
    exact hp.out.pos
  have hmpos : 0 < m := Finset.card_pos.mpr hAn
  by_cases hchar : D * m ^ 3 ≤ p ^ 2
  · have hInc : (m ^ 2 + 2 * distinctLineIncidence A) ^ 4 ≤ K * m ^ 11 := by
      simpa [StevensDeZeeuwWeightedCorollary, A, m] using hSdZ hchar
    have hAgg : W ≤ m ^ 2 + 2 * distinctLineIncidence A := by
      simpa [A, m, W] using
        (weightedLineIncidence_le_diagonal_add_distinct hA hAn htwo)
    have hW : W ^ 4 ≤ K * m ^ 11 :=
      (Nat.pow_le_pow_left hAgg 4).trans hInc
    calc
      (p - 2) ^ 8 ≤ N ^ 8 := Nat.pow_le_pow_left hN 8
      _ = (N ^ 2) ^ 4 := by ring
      _ ≤ (m * W) ^ 4 := Nat.pow_le_pow_left hCS 4
      _ = m ^ 4 * W ^ 4 := by ring
      _ ≤ m ^ 4 * (K * m ^ 11) := Nat.mul_le_mul_left (m ^ 4) hW
      _ = K * m ^ 15 := by ring
      _ ≤ (K + D ^ 4) * m ^ 15 := by
        exact Nat.mul_le_mul_right (m ^ 15) (Nat.le_add_right K (D ^ 4))
  · have hp2 : p ^ 2 ≤ D * m ^ 3 := by omega
    have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hmpos)
    have hmPow : m ^ 12 ≤ m ^ 15 := pow_le_pow_right' hmone (by omega)
    calc
      (p - 2) ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left (Nat.sub_le p 2) 8
      _ = (p ^ 2) ^ 4 := by ring
      _ ≤ (D * m ^ 3) ^ 4 := Nat.pow_le_pow_left hp2 4
      _ = D ^ 4 * m ^ 12 := by ring
      _ ≤ D ^ 4 * m ^ 15 := Nat.mul_le_mul_left (D ^ 4) hmPow
      _ ≤ (K + D ^ 4) * m ^ 15 := by
        exact Nat.mul_le_mul_right (m ^ 15) (Nat.le_add_left (D ^ 4) K)

end MerelyTrue.FactorialResidues
