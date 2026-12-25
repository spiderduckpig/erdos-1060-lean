module

public import Fibers.Data
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

/-!
# The constant ratio of the two mass products

After clearing denominators, each side is a polynomial over the naturals.
We check the identity by Kronecker substitution. The value at one bounds
every coefficient, so evaluating at a larger base stores each coefficient
in a separate digit. Both bounds and the equality are checked in the kernel.
-/

namespace Fibers

open Polynomial

private theorem split_eval (p : ℕ[X]) (x : ℕ) :
    p.eval x = p.divX.eval x * x + p.coeff 0 := by
  simpa only [eval_add, eval_mul_X, eval_C] using
    congrArg (Polynomial.eval x) (divX_mul_X_add p).symm

/-- Read the coefficients one digit at a time, shifting with `divX`. -/
private theorem coeff_eq (k : ℕ) {B : ℕ} {p q : ℕ[X]}
    (hp : p.eval 1 < B) (hq : q.eval 1 < B) (he : p.eval B = q.eval B) :
    p.coeff k = q.coeff k := by
  rw [split_eval p 1, mul_one] at hp
  rw [split_eval q 1, mul_one] at hq
  rw [split_eval p B, split_eval q B] at he
  have hp₀ := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hp
  have hq₀ := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hq
  have h₀ : p.coeff 0 = q.coeff 0 := by
    simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₀, Nat.mod_eq_of_lt hq₀] using
      congrArg (fun t => t % B) he
  cases k with
  | zero => exact h₀
  | succ k =>
    rw [h₀] at he
    have hB := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
    have he' := Nat.eq_of_mul_eq_mul_right hB (Nat.add_right_cancel he)
    have hp' := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hp
    have hq' := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq
    simpa only [coeff_divX] using coeff_eq k hp' hq' he'

/-- Homogenization of the geometric sum of length `e + 1`. -/
private def geom {R : Type} [CommSemiring R] (n d : R) : ℕ → R
  | 0 => 1
  | e + 1 => d * geom n d e + n ^ (e + 1)

/-- The mass at `n/d` with both sides' denominators cleared. -/
private def factor {R : Type} [CommSemiring R] (n d : R) (a b : ℕ) : R :=
  n ^ a * geom n d a * d ^ (2 * b)

private def side (u v : Row → ℕ) (c x : ℕ) : ℕ :=
  c * (rows.map fun r => factor (r.num x) r.den (u r) (v r)).prod

private noncomputable def sidePoly (u v : Row → ℕ) (c : ℕ) : ℕ[X] :=
  C c * (rows.map fun r => factor r.poly (C r.den) (u r) (v r)).prod

private theorem eval_geom (x : ℕ) (n d : ℕ[X]) (e : ℕ) :
    (geom n d e).eval x = geom (n.eval x) (d.eval x) e := by
  induction e with
  | zero => simp [geom]
  | succ e ih => simp only [geom, eval_add, eval_mul, eval_pow, ih]

private theorem eval_sidePoly (u v : Row → ℕ) (c x : ℕ) :
    (sidePoly u v c).eval x = side u v c x := by
  simp only [sidePoly, side, eval_mul, eval_C, eval_list_prod, List.map_map,
    Function.comp_def, factor, eval_pow, eval_geom, Row.poly, eval_fromCoeffs, Row.num]

private def radix : ℕ := 2 ^ 5500

private theorem left_small : side Row.a Row.b ratioB 1 < radix := by decide +kernel
private theorem right_small : side Row.b Row.a ratioA 1 < radix := by decide +kernel

private theorem packed_eq :
    side Row.a Row.b ratioB radix = side Row.b Row.a ratioA radix := by
  decide +kernel

private theorem side_eq (x : ℕ) :
    side Row.a Row.b ratioB x = side Row.b Row.a ratioA x := by
  have h : sidePoly Row.a Row.b ratioB = sidePoly Row.b Row.a ratioA := by
    ext k
    apply coeff_eq k (B := radix)
    · rw [eval_sidePoly]
      exact left_small
    · rw [eval_sidePoly]
      exact right_small
    · rw [eval_sidePoly, eval_sidePoly]
      exact packed_eq
  rw [← eval_sidePoly, ← eval_sidePoly, h]

private theorem geom_scaled (p d e : ℕ) :
    geom (d * p) d e = d ^ e * ∑ j ∈ Finset.range (e + 1), p ^ j := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, ih, Finset.sum_range_succ _ (e + 1), mul_pow, mul_add,
      ← mul_assoc d (d ^ e), ← pow_succ' d]

private theorem factor_scaled (p d a b : ℕ) :
    factor (d * p) d a b = d ^ (2 * (a + b)) * mass p a := by
  rw [factor, geom_scaled, mass, mul_pow, mul_add 2 a b, pow_add, two_mul a, pow_add]
  rw [mul_mul_mul_comm (d ^ a) (p ^ a) (d ^ a), mul_right_comm]

private theorem side_as_prod {x : ℕ} {p : Idx → ℕ}
    (hp : ∀ i, (row i).den * p i = (row i).num x) (u v : Row → ℕ) (c : ℕ) :
    side u v c x =
      (∏ i, (row i).den ^ (2 * (u (row i) + v (row i)))) *
      (c * ∏ i, mass (p i) (u (row i))) := by
  have hrows : rows = List.ofFn row := by
    apply List.ext_getElem
    · simp [rows_length]
    · intro i hi hi'
      rw [List.getElem_ofFn]
      rfl
  rw [side, hrows, List.map_ofFn, List.prod_ofFn]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg (c * ·) (Finset.prod_congr rfl fun i _ => ?_)
  change factor ((row i).num x) (row i).den (u (row i)) (v (row i)) = _
  rw [← hp i, factor_scaled]

/-- The two products have a fixed ratio whenever all sixty quotients are integral. -/
theorem mass_identity (x : ℕ) (p : Idx → ℕ) (hp : ∀ i, (row i).den * p i = (row i).num x) :
    ratioB * (∏ i, mass (p i) (row i).a) = ratioA * (∏ i, mass (p i) (row i).b) := by
  have h := side_eq x
  rw [side_as_prod hp, side_as_prod hp] at h
  have hflip : ∀ i, (row i).b + (row i).a = (row i).a + (row i).b :=
    fun _ => Nat.add_comm ..
  simp only [hflip] at h
  have hd : ∀ i : Idx, 0 < (row i).den := by decide +kernel
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => Nat.pow_pos (hd i)) h

end Fibers
