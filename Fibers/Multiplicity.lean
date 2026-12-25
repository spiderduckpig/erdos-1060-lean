module

public import Fibers.Size
public import Fibers.Counting
public import Fibers.Growth
public import Fibers.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From simultaneous prime values to many preimages

For each chosen parameter the two inputs have the same fixed ratio of
images. Products using a fixed number of the first choice therefore have
equal images. Disjointness of the underlying prime sets makes the products
distinct. No hypothesis on the factorization of the divisor sums is needed.
-/

namespace Fibers
open Filter

def first (P : Family) (s : ℕ) : ℕ := input (values P s) eA
def second (P : Family) (s : ℕ) : ℕ := input (values P s) eB

theorem same_ratio {P : Family} (hr : Realizes P) {s : ℕ} (hp : PrimeAt P s)
    (hinj : Function.Injective (values P s)) :
    ratioB * H (first P s) = ratioA * H (second P s) := by
  rw [first, second, H_input (values P s) eA hp hinj, H_input (values P s) eB hp hinj]
  exact mass_identity (base + step * s) (values P s) (fun i => hr i s)

theorem many {P : Family} (hr : Realizes P)
    {X : ℕ} (hX : 1 ≤ X) (S : Finset ℕ) (hs : Separated P S)
    (hg : ∀ s ∈ S, s ≤ X ∧ PrimeAt P s ∧ Function.Injective (values P s)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (commonCost P * X ^ 248) ^ S.card ∧
      2 ^ S.card ≤ (S.card + 1) * f n := by
  apply many_inputs S (first P) (second P) ratioA ratioB _ ratio_pos.1 ratio_pos.2
  · intro s hm
    obtain ⟨_, hp, hi⟩ := hg s hm
    exact ⟨input_pos _ _ hp, input_pos _ _ hp, input_ne (values P s) eA eB hp hi first_exponents⟩
  · intro s hm t ht hst
    have hc := input_coprime (values P s) (values P t)
    have h (a b : Idx → ℕ) := hc a b (hg s hm).2.1 (hg t ht).2.1 (hs s hm t ht hst)
    exact ⟨h eA eA, h eA eB, h eB eA, h eB eB⟩
  · intro s hm
    exact same_ratio hr (hg s hm).2.1 (hg s hm).2.2
  · intro s hm
    obtain ⟨h, hp, hi⟩ := hg s hm
    exact bound_both hr hX h hp hi

/-- One positive power along any unbounded sequence of cutoffs is sufficient. -/
theorem power_result {P : Family} (hr : Realizes P) (hd : ∀ i, 0 < (P i).natDegree)
    (η : ℝ) (he : 0 < η) (h : ∃ᶠ X : ℕ in atTop, (X : ℝ) ^ η ≤ (good P X).card) :
    Growth (η * Real.log 2 / 248) ∧ ¬ UpperOne ∧ ¬ UpperTwo := by
  have hc : 0 < η * Real.log 2 / 248 :=
    div_pos (mul_pos he (Real.log_pos (by norm_num))) (by norm_num)
  suffices hgr : Growth (η * Real.log 2 / 248) from ⟨hgr, exclude_bounds _ hc hgr⟩
  apply from_counts (commonCost P) (Nat.succ_pos _) η he
  apply (keep_many (distinct hr) hd η he h).mono
  rintro X ⟨hX, S, hpos, hsize, hs, hg⟩
  obtain ⟨n, hn, hnX, hf⟩ := many hr hX S hs hg
  exact ⟨S.card, n, hpos, hn, hsize, hnX, hf⟩

/-- Only the lower bound half of the Bateman–Horn prediction is used. -/
theorem bh_result {P : Family} (hr : Realizes P) (hd : ∀ i, 0 < (P i).natDegree)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
        c * X ≤ ((good P X).card : ℝ) * Real.log X ^ 60) :
    Growth (Real.log 2 / 248) ∧ ¬ UpperOne ∧ ¬ UpperTwo := by
  obtain ⟨c, hc, h⟩ := h
  have hpos : 0 < Real.log 2 / 248 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  suffices hgr : Growth (Real.log 2 / 248) from ⟨hgr, exclude_bounds _ hpos hgr⟩
  intro d hd'
  have hu : max 0 (d / (Real.log 2 / 248)) < 1 :=
    max_lt zero_lt_one ((div_lt_one hpos).mpr hd')
  obtain ⟨η, hη, h1⟩ := exists_between hu
  obtain ⟨he, hlt⟩ := max_lt_iff.mp hη
  have hpow := lower_of_bh (fun X => (good P X).card) c hc h η he h1
  apply (power_result hr hd η he hpow).1 d
  rw [mul_div_assoc]
  exact (div_lt_iff₀ hpos).mp hlt

end Fibers
