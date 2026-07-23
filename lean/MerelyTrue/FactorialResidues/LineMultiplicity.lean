import MerelyTrue.FactorialResidues.Basic

/-!
# Multiplicity two for the transition-line family

This is the closed algebraic content of Lemma 4.1.  No incidence theorem is used.
-/

namespace MerelyTrue.FactorialResidues

variable {F : Type*} [Field F]

/-- On a fixed nonidentity transition line, the ratio `b/a` determines `(a,b)`. -/
theorem pair_eq_of_line_eq_of_ratio_eq
    {a b c d : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hnon : transitionLine a b ≠ identityLine)
    (hline : transitionLine a b = transitionLine c d)
    (hratio : b / a = d / c) :
    (a, b) = (c, d) := by
  let r : F := b / a
  have hr0 : r ≠ 0 := div_ne_zero hb ha
  have hr1 : r ≠ 1 := by
    intro hr
    have hab : b = a := (div_eq_one_iff_eq ha).mp hr
    apply hnon
    subst b
    exact transitionLine_self ha
  have hfac : r * (1 - r) ≠ 0 :=
    mul_ne_zero hr0 (sub_ne_zero.mpr (Ne.symm hr1))
  have hi := congrArg AffineLineData.intercept hline
  rw [transitionLine_intercept_ratio ha, transitionLine_intercept_ratio hc] at hi
  change a * r * (1 - r) = c * (d / c) * (1 - d / c) at hi
  rw [← hratio] at hi
  change a * r * (1 - r) = c * r * (1 - r) at hi
  have hac : a = c := by
    have hcancel : a * (r * (1 - r)) = c * (r * (1 - r)) := by
      simpa [mul_assoc] using hi
    exact mul_right_cancel₀ hfac hcancel
  have hbd : b = d := by
    have hb' : b = r * a := (div_eq_iff ha).mp rfl
    have hd' : d = r * c := (div_eq_iff hc).mp hratio.symm
    rw [hb', hd', hac]
  exact Prod.ext hac hbd

/-- Three representations of one nonidentity line cannot be pairwise distinct. -/
theorem three_representations_have_equal_pair
    {a b c d e f : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0)
    (hnon : transitionLine a b ≠ identityLine)
    (hac : transitionLine a b = transitionLine c d)
    (hae : transitionLine a b = transitionLine e f) :
    (a, b) = (c, d) ∨ (a, b) = (e, f) ∨ (c, d) = (e, f) := by
  have hsqAC : (b / a) ^ 2 = (d / c) ^ 2 := by
    simpa [transitionLine] using congrArg AffineLineData.slope hac
  have hsqAE : (b / a) ^ 2 = (f / e) ^ 2 := by
    simpa [transitionLine] using congrArg AffineLineData.slope hae
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (by simpa [pow_two] using hsqAC) with hAC | hAC
  · exact Or.inl <|
      pair_eq_of_line_eq_of_ratio_eq ha hb hc hnon hac hAC
  · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (by simpa [pow_two] using hsqAE) with hAE | hAE
    · exact Or.inr <| Or.inl <|
        pair_eq_of_line_eq_of_ratio_eq ha hb he hnon hae hAE
    · apply Or.inr (Or.inr ?_)
      apply pair_eq_of_line_eq_of_ratio_eq hc hd he
      · rw [← hac]
        exact hnon
      · exact hac.symm.trans hae
      · linear_combination hAC - hAE

variable [DecidableEq F]

/-- Representations of a line with both parameters in `A`. -/
def representationFiber (A : Finset F) (line : AffineLineData F) : Finset (F × F) :=
  (A ×ˢ A).filter fun ab ↦ transitionLine ab.1 ab.2 = line

/-- Lemma 4.1(ii), in its literal finite-cardinality form. -/
theorem representationFiber_card_le_two
    {A : Finset F} {line : AffineLineData F}
    (hA : ∀ x ∈ A, x ≠ 0)
    (hnon : line ≠ identityLine) :
    (representationFiber A line).card ≤ 2 := by
  classical
  by_cases h0 : representationFiber A line = ∅
  · simp [h0]
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hpdata := (Finset.mem_filter.mp hp)
    have hpA := Finset.mem_product.mp hpdata.1
    have hpnon : transitionLine p.1 p.2 ≠ identityLine := by
      intro hpid
      apply hnon
      exact hpdata.2.symm.trans hpid
    have herase : ((representationFiber A line).erase p).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro q r hq hr
      have hq' := Finset.mem_erase.mp hq
      have hr' := Finset.mem_erase.mp hr
      have hqdata := Finset.mem_filter.mp hq'.2
      have hrdata := Finset.mem_filter.mp hr'.2
      have hqA := Finset.mem_product.mp hqdata.1
      have hrA := Finset.mem_product.mp hrdata.1
      have hthree := three_representations_have_equal_pair
        (hA p.1 hpA.1) (hA p.2 hpA.2)
        (hA q.1 hqA.1) (hA q.2 hqA.2)
        (hA r.1 hrA.1)
        hpnon
        (hpdata.2.trans hqdata.2.symm)
        (hpdata.2.trans hrdata.2.symm)
      rcases hthree with hpq | hpr | hqr
      · exact (hq'.1 hpq.symm).elim
      · exact (hr'.1 hpr.symm).elim
      · exact hqr
    calc
      (representationFiber A line).card =
          ((representationFiber A line).erase p).card + 1 :=
        (Finset.card_erase_add_one hp).symm
      _ ≤ 1 + 1 := Nat.add_le_add_right herase 1
      _ = 2 := rfl

end MerelyTrue.FactorialResidues
