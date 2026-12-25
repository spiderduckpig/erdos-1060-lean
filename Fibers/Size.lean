module

public import Fibers.Selection
public import Fibers.Arithmetic
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Size of a single image

Both choices of exponents have total weighted degree 124. The divisor-sum
product doubles this to 248. The multiplicative constant below depends on
the fixed polynomials but is uniform in the parameter and its cutoff.
-/

namespace Fibers
open Polynomial Finset

def eA (i : Idx) : ℕ := (row i).a
def eB (i : Idx) : ℕ := (row i).b

private theorem total_A : ∑ i : Idx, (row i).deg * (2 * eA i) = 248 := by
  rw [← List.sum_ofFn]
  decide +kernel

private theorem total_B : ∑ i : Idx, (row i).deg * (2 * eB i) = 248 := by
  rw [← List.sum_ofFn]
  decide +kernel

private theorem bound_eval (p : ℕ[X]) {s t d : ℕ} (ht : 1 ≤ t)
    (hst : s ≤ t) (hd : p.natDegree ≤ d) : p.eval s ≤ p.eval 1 * t ^ d := by
  rw [eval_eq_sum_range, eval_eq_sum_range, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left hst i).trans
    (Nat.pow_le_pow_right ht (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hd))

private theorem bound_mass (p e : ℕ) (hp : 1 ≤ p) :
    mass p e ≤ (e + 1) * p ^ (2 * e) := by
  have h : ∑ j ∈ range (e + 1), p ^ j ≤ ∑ _j ∈ range (e + 1), p ^ e :=
    sum_le_sum fun _ hj => Nat.pow_le_pow_right hp (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [sum_const, card_range, smul_eq_mul] at h
  unfold mass
  apply (Nat.mul_le_mul_left (p ^ e) h).trans
  rw [mul_left_comm, two_mul, pow_add]

def cost (P : Family) (e : Idx → ℕ) : ℕ :=
  ∏ i, (e i + 1) * (P i).eval 1 ^ (2 * e i)

def commonCost (P : Family) : ℕ := cost P eA + cost P eB + 1

private theorem bound_product {P : Family} (hr : Realizes P)
    (e : Idx → ℕ) (he : ∑ i : Idx, (row i).deg * (2 * e i) = 248)
    {s t : ℕ} (ht : 1 ≤ t) (hs : s ≤ t) (hp : PrimeAt P s)
    (hinj : Function.Injective (values P s)) :
    H (input (values P s) e) ≤ cost P e * t ^ 248 := by
  rw [H_input (values P s) e hp hinj, cost, ← he, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  refine (bound_mass _ _ (hp i).pos).trans ?_
  have hev := bound_eval (P i) ht hs (degree_le_row hr i)
  rw [pow_mul t (row i).deg, mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hev _)

theorem bound_both {P : Family} (hr : Realizes P)
    {s t : ℕ} (ht : 1 ≤ t) (hs : s ≤ t) (hp : PrimeAt P s)
    (hinj : Function.Injective (values P s)) :
    H (input (values P s) eA) ≤ commonCost P * t ^ 248 ∧
    H (input (values P s) eB) ≤ commonCost P * t ^ 248 := by
  constructor
  · exact (bound_product hr eA total_A ht hs hp hinj).trans
      (Nat.mul_le_mul_right _ (show cost P eA ≤ commonCost P by unfold commonCost; omega))
  · exact (bound_product hr eB total_B ht hs hp hinj).trans
      (Nat.mul_le_mul_right _ (show cost P eB ≤ commonCost P by unfold commonCost; omega))

end Fibers
