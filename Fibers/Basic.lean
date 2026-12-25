module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Fibers

open Polynomial Filter

/-- The product of a positive integer with the sum of its divisors. -/
def H (k : ℕ) : ℕ := k * ArithmeticFunction.sigma 1 k

/-- The number of positive preimages of n. Every such preimage divides n. -/
def f (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => H k = n)).card

/-- The contribution of a prime power to the product. -/
def mass (p e : ℕ) : ℕ := p ^ e * ∑ j ∈ Finset.range (e + 1), p ^ j

/-- Evaluate coefficients in ascending order. -/
def horner (cs : List ℕ) (x : ℕ) : ℕ := cs.foldr (fun c y => c + x * y) 0

/-- The polynomial with the given coefficients in ascending order. -/
noncomputable def fromCoeffs (cs : List ℕ) : ℕ[X] :=
  cs.foldr (fun c y => C c + X * y) 0

/-- Each row specifies a numerator, a positive denominator and the two exponents. -/
structure Row where
  cs : List ℕ
  den : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def Row.num (r : Row) (x : ℕ) : ℕ := horner r.cs x
noncomputable def Row.poly (r : Row) : ℕ[X] := fromCoeffs r.cs
def Row.deg (r : Row) : ℕ := r.cs.length - 1

theorem eval_fromCoeffs (cs : List ℕ) (x : ℕ) :
    (fromCoeffs cs).eval x = horner cs x := by
  induction cs with
  | nil => simp [fromCoeffs, horner]
  | cons c cs ih =>
    change (C c + X * fromCoeffs cs).eval x = c + x * horner cs x
    simp [ih]

abbrev Idx := Fin 60
abbrev Family := Idx → ℕ[X]

/-- Each prime has some argument at which it divides none of the values. -/
def NoFixed (P : Family) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ s : ℕ, ∀ i, ¬ p ∣ (P i).eval s

def PrimeAt (P : Family) (s : ℕ) : Prop := ∀ i, ((P i).eval s).Prime

/-- The normalized log count exceeds every strictly smaller constant arbitrarily far out. -/
def Growth (c : ℝ) : Prop :=
  ∀ d : ℝ, d < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧
    d * Real.log n < Real.log (f n) * Real.log (Real.log n)

def UpperOne : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ (ε / Real.log (Real.log n))

def UpperTwo : Prop :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ A * Real.log n ^ C

end Fibers
