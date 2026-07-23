import MerelyTrue.FactorialResidues.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# The `p - 2` factorial transitions

This file formalizes Lemma 3.1, including the distinctness of the ordered pairs.
-/

namespace MerelyTrue.FactorialResidues

/-- The factorial residue set.  We include `0!`; this is the same set as the paper's
`1!, ..., (p-1)!` because `0! = 1! = 1`. -/
def factorialResidues (p : ℕ) : Finset (ZMod p) :=
  (Finset.range p).image fun n ↦ (n.factorial : ZMod p)

/-- The ordered pair `(n!, (n+1)!)`. -/
def factorialPair (p n : ℕ) : ZMod p × ZMod p :=
  ((n.factorial : ZMod p), ((n + 1).factorial : ZMod p))

/-- All successful transition pairs in a finite set. -/
def transitionPairs {F : Type*} [Field F] [DecidableEq F] (A : Finset F) : Finset (F × F) :=
  (A ×ˢ A).filter fun xa ↦ transition xa.2 xa.1 ∈ A

/-- The transition count `ℕ(A)` from the paper. -/
def transitionCount {F : Type*} [Field F] [DecidableEq F] (A : Finset F) : ℕ :=
  (transitionPairs A).card

/-- The explicit `p-2` witness pairs used in Lemma 3.1. -/
def factorialWitnessPairs (p : ℕ) : Finset (ZMod p × ZMod p) :=
  (Finset.range (p - 2)).image (factorialPair p)

theorem cast_factorial_ne_zero {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  intro hzero
  have hdiv : p ∣ n.factorial :=
    (ZMod.natCast_eq_zero_iff n.factorial p).mp hzero
  exact (not_le_of_gt hn) ((hp.dvd_factorial).mp hdiv)

theorem factorialResidues_zero_not_mem {p : ℕ} (hp : p.Prime) :
    (0 : ZMod p) ∉ factorialResidues p := by
  intro hzero
  rcases Finset.mem_image.mp hzero with ⟨n, hn, hcast⟩
  have hnlt : n < p := Finset.mem_range.mp hn
  exact cast_factorial_ne_zero hp hnlt hcast

theorem factorialResidues_card_le (p : ℕ) : (factorialResidues p).card ≤ p := by
  simpa [factorialResidues] using Finset.card_image_le (s := Finset.range p)

theorem factorial_mem_factorialResidues {p n : ℕ} (hn : n < p) :
    (n.factorial : ZMod p) ∈ factorialResidues p := by
  exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩

/-- Three consecutive factorials obey the paper's transition identity. -/
theorem transition_factorial_eq {p n : ℕ} [Fact p.Prime] :
    transition ((n + 1).factorial : ZMod p) (n.factorial : ZMod p) =
      ((n + 2).factorial : ZMod p) := by
  let x : ZMod p := (n.factorial : ZMod p)
  let k : ZMod p := (n + 1 : ℕ)
  have ha : ((n + 1).factorial : ZMod p) = k * x := by
    simp [x, k, Nat.factorial_succ]
  have hz : ((n + 2).factorial : ZMod p) = (k + 1) * (k * x) := by
    simp [x, k, Nat.factorial_succ]
  have hdiv : (k * x) ^ 2 / x = k ^ 2 * x := by
    calc
      (k * x) ^ 2 / x = k ^ 2 * (x * x / x) := by
        rw [pow_two, pow_two]
        ring
      _ = k ^ 2 * x := by rw [mul_self_div_self]
  rw [ha, hz]
  change transition (k * x) x = (k + 1) * (k * x)
  simp only [transition, hdiv]
  ring

/-- The map `n ↦ (n!, (n+1)!)` is injective in the range used by the proof. -/
theorem factorialPair_injOn {p : ℕ} [hp : Fact p.Prime] :
    Set.InjOn (factorialPair p) {n : ℕ | n < p - 2} := by
  intro n hn m hm hpair
  change n < p - 2 at hn
  change m < p - 2 at hm
  have hnlt : n < p := by omega
  have hmlt : m < p := by omega
  have hn1lt : n + 1 < p := by omega
  have hm1lt : m + 1 < p := by omega
  have hxne : (n.factorial : ZMod p) ≠ 0 := cast_factorial_ne_zero hp.out hnlt
  have hx := congrArg Prod.fst hpair
  have ha := congrArg Prod.snd hpair
  change (n.factorial : ZMod p) = (m.factorial : ZMod p) at hx
  change ((n + 1).factorial : ZMod p) = ((m + 1).factorial : ZMod p) at ha
  simp only [Nat.factorial_succ, Nat.cast_mul] at ha
  rw [← hx] at ha
  have hcast : ((n + 1 : ℕ) : ZMod p) = (m + 1 : ℕ) :=
    mul_right_cancel₀ hxne ha
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hn1lt, ZMod.val_natCast_of_lt hm1lt] at hval
  omega

theorem factorialWitnessPairs_card {p : ℕ} [Fact p.Prime] :
    (factorialWitnessPairs p).card = p - 2 := by
  rw [factorialWitnessPairs, Finset.card_image_iff.mpr]
  · exact Finset.card_range _
  · intro n hn m hm hpair
    exact factorialPair_injOn (Finset.mem_range.mp hn) (Finset.mem_range.mp hm) hpair

theorem factorialWitnessPairs_subset_transitionPairs {p : ℕ} [hp : Fact p.Prime] :
    factorialWitnessPairs p ⊆ transitionPairs (factorialResidues p) := by
  intro xa hxa
  rcases Finset.mem_image.mp hxa with ⟨n, hn, rfl⟩
  have hnrange : n < p - 2 := Finset.mem_range.mp hn
  have hnlt : n < p := by omega
  have hn1lt : n + 1 < p := by omega
  have hn2lt : n + 2 < p := by omega
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_product.mpr
      ⟨factorial_mem_factorialResidues hnlt, factorial_mem_factorialResidues hn1lt⟩
  · simpa [factorialPair, transition_factorial_eq] using
      (factorial_mem_factorialResidues hn2lt)

/-- Lemma 3.1: at least `p-2` distinct factorial transitions occur. -/
theorem transitionCount_factorialResidues_ge {p : ℕ} [Fact p.Prime] :
    p - 2 ≤ transitionCount (factorialResidues p) := by
  rw [transitionCount, ← factorialWitnessPairs_card]
  exact Finset.card_le_card factorialWitnessPairs_subset_transitionPairs

end MerelyTrue.FactorialResidues
