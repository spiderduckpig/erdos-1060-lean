module

public import Fibers.Basic

@[expose] public section

namespace Fibers

/-- The integer specified by a family of bases and their exponents. -/
def input (p : Idx → ℕ) (e : Idx → ℕ) : ℕ := ∏ i, p i ^ e i

theorem H_input (p e : Idx → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) :
    H (input p e) = ∏ i, mass (p i) (e i) := by
  rw [H, input, ArithmeticFunction.isMultiplicative_sigma.map_prod
    (fun i => p i ^ e i) Finset.univ, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [mass, ArithmeticFunction.sigma_one_apply_prime_pow (hp i)]
  · intro i _ j _ hij
    exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (hi.ne hij)

theorem input_pos (p e : Idx → ℕ) (hp : ∀ i, (p i).Prime) : 0 < input p e := by
  unfold input
  exact Finset.prod_pos fun i _ => pow_pos (hp i).pos _

/-- Each exponent can be recovered from the product, even when it is zero. -/
private theorem factorization_input (p e : Idx → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (i : Idx) : (input p e).factorization (p i) = e i := by
  rw [input, Nat.factorization_prod_apply]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact Nat.factorization_pow_self (hp i)
    · intro j _ hji
      rw [(hp j).factorization_pow, Finsupp.single_eq_of_ne (hi.ne hji.symm)]
  · exact fun j _ => pow_ne_zero _ (hp j).ne_zero

theorem input_ne (p e d : Idx → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (h : e 0 ≠ d 0) : input p e ≠ input p d := by
  intro heq
  apply h
  rw [← factorization_input p e hp hi 0, heq, factorization_input p d hp hi 0]

theorem input_coprime (p q e d : Idx → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (h : ∀ i j, p i ≠ q j) : (input p e).Coprime (input q d) := by
  unfold input
  refine Nat.coprime_fintype_prod_left_iff.mpr fun i =>
    Nat.coprime_fintype_prod_right_iff.mpr fun j => ?_
  exact Nat.coprime_pow_primes _ _ (hp i) (hq j) (h i j)

end Fibers
