import MerelyTrue.FactorialResidues.FactorialTransitions
import MerelyTrue.FactorialResidues.LineMultiplicity
import Mathlib.Algebra.Order.Chebyshev

/-!
# Cauchy--Schwarz and affine linearization of the second moment

Everything in this file is finite combinatorics and field algebra.  The external
Stevens--de Zeeuw incidence estimate is not assumed here.
-/

namespace MerelyTrue.FactorialResidues

variable {F : Type*} [Field F] [DecidableEq F]

/-- The paper's `R(x)`. -/
def responseCount (A : Finset F) (x : F) : ℕ :=
  (A.filter fun a ↦ transition a x ∈ A).card

/-- The paper's `M(a,b)`. -/
def coincidenceCount (A : Finset F) (a b : F) : ℕ :=
  (A.filter fun x ↦ transition a x ∈ A ∧ transition b x ∈ A).card

/-- Number of incidences made by one affine line with `A × A`. -/
def lineIncidenceCount (A : Finset F) (line : AffineLineData F) : ℕ :=
  (A.filter fun u ↦ line.eval u ∈ A).card

/-- The second moment `∑_x R(x)^2`. -/
def secondMoment (A : Finset F) : ℕ :=
  ∑ x ∈ A, responseCount A x ^ 2

/-- The line incidence sum with the original `(a,b)` multiplicities retained. -/
def weightedLineIncidence (A : Finset F) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ A, lineIncidenceCount A (transitionLine a b)

theorem transitionCount_eq_sum_response (A : Finset F) :
    transitionCount A = ∑ x ∈ A, responseCount A x := by
  classical
  unfold transitionCount transitionPairs
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _hx
  rw [responseCount, Finset.card_filter]

/-- Equation (1), before rewriting the second moment as a sum of `M(a,b)`. -/
theorem transitionCount_sq_le_card_mul_secondMoment (A : Finset F) :
    transitionCount A ^ 2 ≤ A.card * secondMoment A := by
  rw [transitionCount_eq_sum_response, secondMoment]
  exact sq_sum_le_card_mul_sum_sq

theorem secondMoment_eq_sum_coincidence (A : Finset F) :
    secondMoment A = ∑ a ∈ A, ∑ b ∈ A, coincidenceCount A a b := by
  classical
  have hleft : secondMoment A =
      ∑ x ∈ A, (∑ a ∈ A, if transition a x ∈ A then 1 else 0) ^ 2 := by
    unfold secondMoment
    apply Finset.sum_congr rfl
    intro x _hx
    rw [responseCount, Finset.card_filter]
  have hright : (∑ a ∈ A, ∑ b ∈ A, coincidenceCount A a b) =
      ∑ a ∈ A, ∑ b ∈ A,
        ∑ x ∈ A,
          if transition a x ∈ A ∧ transition b x ∈ A then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    rw [coincidenceCount, Finset.card_filter]
  rw [hleft, hright]
  simp_rw [pow_two, Finset.sum_mul_sum]
  have hite (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P then (1 : ℕ) else 0) * (if Q then 1 else 0) =
        if P ∧ Q then 1 else 0 := by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  simp_rw [hite]
  let f : F → F → F → ℕ := fun x a b ↦
    if transition a x ∈ A ∧ transition b x ∈ A then 1 else 0
  change (∑ x ∈ A, ∑ a ∈ A, ∑ b ∈ A, f x a b) =
    ∑ a ∈ A, ∑ b ∈ A, ∑ x ∈ A, f x a b
  calc
    _ = ∑ a ∈ A, ∑ x ∈ A, ∑ b ∈ A, f x a b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact Finset.sum_comm

/-- Equation (3): each common-transition fiber injects into the incidences of `ℓ_{a,b}`. -/
theorem coincidenceCount_le_lineIncidenceCount
    {A : Finset F} {a b : F}
    (hA : ∀ x ∈ A, x ≠ 0) (ha : a ∈ A) :
    coincidenceCount A a b ≤ lineIncidenceCount A (transitionLine a b) := by
  classical
  apply Finset.card_le_card_of_injOn (transition a)
  · intro x hx
    have hxdata := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    constructor
    · exact hxdata.2.1
    · have hcomp := transition_comp_inverse (a := a) (b := b)
          (u := transition a x) (hA a ha)
      rw [transitionInv_transition (hA a ha)] at hcomp
      simpa [hcomp] using hxdata.2.2
  · intro x hx y hy hxy
    apply transition_injectiveOn_nonzero (hA a ha)
    · exact hA x (Finset.mem_filter.mp hx).1
    · exact hA y (Finset.mem_filter.mp hy).1
    · exact hxy

/-- The fully internal linearization bound `∑_x R(x)^2 ≤ ∑_{a,b} I(ℓ_{a,b})`. -/
theorem secondMoment_le_weightedLineIncidence
    {A : Finset F} (hA : ∀ x ∈ A, x ≠ 0) :
    secondMoment A ≤ weightedLineIncidence A := by
  rw [secondMoment_eq_sum_coincidence, weightedLineIncidence]
  exact Finset.sum_le_sum fun a ha ↦
    Finset.sum_le_sum fun b _hb ↦ coincidenceCount_le_lineIncidenceCount hA ha

/-- Cauchy--Schwarz followed by the closed affine-linearization step. -/
theorem transitionCount_sq_le_card_mul_weightedLineIncidence
    {A : Finset F} (hA : ∀ x ∈ A, x ≠ 0) :
    transitionCount A ^ 2 ≤ A.card * weightedLineIncidence A :=
  (transitionCount_sq_le_card_mul_secondMoment A).trans <|
    Nat.mul_le_mul_left A.card (secondMoment_le_weightedLineIncidence hA)

end MerelyTrue.FactorialResidues
