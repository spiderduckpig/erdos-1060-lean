module

public import Fibers.Multiplicity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The qualitative prime-value assumption

Infinitely many simultaneous prime values suffice for unbounded multiplicity.
No asymptotic estimate for the number of successful parameters is needed here.
-/

namespace Fibers
open Filter

private theorem pow_bound (m : ℕ) (h : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ]
    nlinarith [show 0 ≤ (m - 4) * (m - 4) from Nat.zero_le _]

theorem unbounded {P : Family} (hr : Realizes P) (hd : ∀ i, 0 < (P i).natDegree)
    (h : ∃ᶠ s : ℕ in atTop, PrimeAt P s) (K : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ K ≤ f n := by
  have hi := h.and_eventually (eventually_injective (distinct hr))
  let A := {s | PrimeAt P s ∧ Function.Injective (values P s)}
  have hinf : A.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨b, hb, hb'⟩ := frequently_atTop.mp hi (a + 1)
    exact ⟨b, hb', hb⟩
  obtain ⟨T, ht, hcard⟩ := hinf.exists_subset_card_eq (3600 * (2 * K + 4))
  obtain ⟨S, hs, hsep, hsize⟩ := select hd T
  rw [hcard] at hsize
  have hm : 2 * K + 4 ≤ S.card := by omega
  obtain ⟨X, hX⟩ := S.finite_toSet.bddAbove
  have hg : ∀ s ∈ S, s ≤ X + 1 ∧ PrimeAt P s ∧ Function.Injective (values P s) :=
    fun s hn => ⟨Nat.le_succ_of_le (hX hn), ht (hs hn)⟩
  obtain ⟨n, hn, _, hf⟩ := many hr (Nat.succ_pos X) S hsep hg
  have hb : (S.card + 1) * K ≤ S.card * S.card := by nlinarith
  exact ⟨n, hn, Nat.le_of_mul_le_mul_left
    ((hb.trans (pow_bound _ (by omega))).trans hf) (Nat.succ_pos _)⟩

end Fibers
