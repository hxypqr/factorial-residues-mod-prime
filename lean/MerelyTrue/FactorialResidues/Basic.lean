import Mathlib

/-!
# The fractional-linear family behind factorial residues

This file formalizes the elementary algebra in Sections 3 and 4 of
Xiyu Hu's *A Super-Square-Root Lower Bound for Factorial Residues Modulo a Prime*.
The incidence-geometric estimate is deliberately not imported here.
-/

namespace MerelyTrue.FactorialResidues

variable {F : Type*} [Field F]

/-- The fractional-linear transition `T_a(x) = a + a^2/x`. -/
def transition (a x : F) : F := a + a ^ 2 / x

/-- The inverse formula for `transition a` away from `a`. -/
def transitionInv (a u : F) : F := a ^ 2 / (u - a)

/-- An affine line, represented by its slope and intercept. -/
@[ext]
structure AffineLineData (F : Type*) [Field F] where
  slope : F
  intercept : F
  deriving DecidableEq

/-- Evaluation of an affine line at a field element. -/
def AffineLineData.eval (line : AffineLineData F) (u : F) : F :=
  line.slope * u + line.intercept

/-- The line obtained from `T_b ∘ T_a⁻¹`. -/
def transitionLine (a b : F) : AffineLineData F where
  slope := (b / a) ^ 2
  intercept := b - b ^ 2 / a

/-- The identity affine line `v = u`. -/
def identityLine : AffineLineData F where
  slope := 1
  intercept := 0

@[simp]
theorem identityLine_eval (u : F) : (identityLine : AffineLineData F).eval u = u := by
  simp [identityLine, AffineLineData.eval]

theorem transitionInv_ne_zero {a u : F} (ha : a ≠ 0) (hu : u ≠ a) :
    transitionInv a u ≠ 0 := by
  simp [transitionInv, ha, sub_ne_zero.mpr hu]

/-- The displayed inverse formula really is a left inverse on `F×`. -/
theorem transitionInv_transition {a x : F} (ha : a ≠ 0) :
    transitionInv a (transition a x) = x := by
  simp [transitionInv, transition, ha]

/-- `T_a` is injective on nonzero inputs. -/
theorem transition_injectiveOn_nonzero {a : F} (ha : a ≠ 0) :
    Set.InjOn (transition a) {x : F | x ≠ 0} := by
  intro x hx y hy hxy
  have := congrArg (transitionInv a) hxy
  simpa [transitionInv_transition ha] using this

/-- Algebraic linearization: `T_b(T_a⁻¹(u))` is the affine map in equation (2). -/
theorem transition_comp_inverse {a b u : F} (ha : a ≠ 0) :
    transition b (transitionInv a u) = (transitionLine a b).eval u := by
  simp only [transition, transitionInv, transitionLine, AffineLineData.eval]
  field_simp [ha]
  ring

/-- A convenient ratio form for the line intercept. -/
theorem transitionLine_intercept_ratio {a b : F} (ha : a ≠ 0) :
    (transitionLine a b).intercept = a * (b / a) * (1 - b / a) := by
  change b - b ^ 2 / a = a * (b / a) * (1 - b / a)
  field_simp [ha]

@[simp]
theorem transitionLine_self {a : F} (ha : a ≠ 0) :
    transitionLine a a = identityLine := by
  ext
  · simp [transitionLine, identityLine, ha]
  · change a - a ^ 2 / a = 0
    field_simp [ha]
    ring

/-- For nonzero parameters in odd characteristic, the identity line occurs only diagonally. -/
theorem transitionLine_eq_identity_iff
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (htwo : (2 : F) ≠ 0) :
    transitionLine a b = identityLine ↔ a = b := by
  constructor
  · intro h
    have hs : (b / a) ^ 2 = 1 := by
      simpa [transitionLine, identityLine] using congrArg AffineLineData.slope h
    have hi : b - b ^ 2 / a = 0 := by
      simpa [transitionLine, identityLine] using congrArg AffineLineData.intercept h
    rcases (sq_eq_one_iff).mp (by simpa [pow_two] using hs) with hr | hr
    · exact ((div_eq_one_iff_eq ha).mp hr).symm
    · have hba : b = -a := by
        have hmul := (div_eq_iff ha).mp hr
        simpa using hmul
      subst b
      have hi' : -(2 : F) * a = 0 := by
        calc
          -(2 : F) * a = -a - (-a) ^ 2 / a := by
            field_simp [ha]
            ring
          _ = 0 := hi
      rcases mul_eq_zero.mp hi' with h | h
      · exact (htwo (neg_eq_zero.mp h)).elim
      · exact (ha h).elim
  · rintro rfl
    exact transitionLine_self ha

end MerelyTrue.FactorialResidues
