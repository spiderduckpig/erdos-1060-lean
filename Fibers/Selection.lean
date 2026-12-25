module

public import Fibers.Transport
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Selecting parameters with disjoint sets of prime values

There are only finitely many parameters at which two different polynomials
have the same value. For the remaining parameters a maximal disjoint
subfamily loses at most a factor of 60², since every polynomial is strictly
increasing on the naturals.
-/

namespace Fibers
open Polynomial Filter Finset

def values (P : Family) (s : ℕ) (i : Idx) := (P i).eval s

def Separated (P : Family) (S : Finset ℕ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i j, values P s i ≠ values P t j

private theorem eval_inj (p : ℕ[X]) (hp : 0 < p.natDegree) :
    Function.Injective (fun n => p.eval n) := by
  suffices StrictMono (fun n => p.eval n) from this.injective
  intro a b hab
  dsimp only
  rw [eval_eq_sum_range, eval_eq_sum_range]
  refine Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le _)) ?_
  refine ⟨p.natDegree, mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  have h0 : p ≠ 0 := by intro h; simp [h] at hp
  rw [coeff_natDegree]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab hp.ne')
    (Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr h0))

private theorem eventually_different (p q : ℕ[X]) (h : p ≠ q) :
    ∀ᶠ s : ℕ in atTop, p.eval s ≠ q.eval s := by
  let φ := Nat.castRingHom ℚ
  have hinj : Function.Injective φ := Nat.cast_injective
  have hd : p.map φ - q.map φ ≠ 0 :=
    sub_ne_zero.mpr ((Polynomial.map_injective φ hinj).ne h)
  have hf := finite_setOfPred_isRoot hd
  obtain ⟨n, hn⟩ := (hf.preimage (f := φ) hinj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop n] with s hs
  intro he
  apply hs.not_ge
  apply hn
  change (p.map φ - q.map φ).eval (φ s) = 0
  rw [eval_sub, eval_map_apply, eval_map_apply, he, sub_self]

theorem eventually_injective {P : Family} (h : Function.Injective P) :
    ∀ᶠ s : ℕ in atTop, Function.Injective (values P s) := by
  suffices ∀ᶠ s : ℕ in atTop, ∀ i j, i ≠ j → values P s i ≠ values P s j by
    filter_upwards [this] with s hs
    intro i j hij
    exact by_contradiction (fun hne => hs i j hne hij)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · exact (eventually_different (P i) (P j) (h.ne hij)).mono (fun _ hs _ => hs)

private theorem extend {P : Family} {S : Finset ℕ} {x : ℕ}
    (hs : Separated P S) (h : ∀ y ∈ S, ∀ i j, values P y i ≠ values P x j) :
    Separated P (insert x S) := by
  intro s h₁ t h₂ hst i j
  rcases mem_insert.mp h₁ with rfl | H₁ <;> rcases mem_insert.mp h₂ with rfl | H₂
  · exact (hst rfl).elim
  · exact (h t H₂ j i).symm
  · exact h s H₁ i j
  · exact hs s H₁ t H₂ hst i j

theorem select {P : Family} (hd : ∀ i, 0 < (P i).natDegree) (T : Finset ℕ) :
    ∃ S ⊆ T, Separated P S ∧ T.card ≤ 3600 * S.card := by
  classical
  let F := T.powerset.filter (Separated P)
  have h0 : F.Nonempty := ⟨∅, by simp [F, Separated]⟩
  obtain ⟨S, hS, hm⟩ := exists_max_image F card h0
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hS
  refine ⟨S, mem_powerset.mp hsub, hsep, ?_⟩
  have hit : ∀ x ∈ T, ∃ y ∈ S, ∃ i j, values P y i = values P x j := by
    intro x hx
    by_cases hin : x ∈ S
    · exact ⟨x, hin, 0, 0, rfl⟩
    by_contra! hno
    have hlt := hm (insert x S) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hsub)), extend hsep hno⟩)
    rw [card_insert_of_notMem hin] at hlt
    exact Nat.not_succ_le_self _ hlt
  let decode (a : ℕ × Idx × Idx) : ℕ :=
    Function.invFun (fun n => (P a.2.2).eval n) (values P a.1 a.2.1)
  have hsur : Set.SurjOn decode (↑(S ×ˢ ((univ : Finset Idx) ×ˢ (univ : Finset Idx)))) (↑T) := by
    intro x hx
    obtain ⟨y, hy, i, j, h⟩ := hit x hx
    refine ⟨(y, i, j), by simp [hy], ?_⟩
    change Function.invFun (fun n => (P j).eval n) (values P y i) = x
    rw [h]
    exact Function.leftInverse_invFun (eval_inj (P j) (hd j)) x
  apply (card_le_card_of_surjOn decode hsur).trans
  rw [card_product, card_product, card_univ, Fintype.card_fin, mul_comm]

/-- The parameters from 1 through X for which all values are prime. -/
def good (P : Family) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun s => ∀ i, ((P i).eval s).Prime)

/-- Large sets of successful parameters yield large separated sets. -/
theorem keep_many {P : Family} (hi : Function.Injective P)
    (hd : ∀ i, 0 < (P i).natDegree) (η : ℝ) (he : 0 < η)
    (h : ∃ᶠ X : ℕ in atTop, (X : ℝ) ^ η ≤ (good P X).card) :
    ∃ᶠ X : ℕ in atTop, 1 ≤ X ∧ ∃ S : Finset ℕ, 1 ≤ S.card ∧
      (X : ℝ) ^ η ≤ 7200 * (S.card : ℝ) ∧ Separated P S ∧
      ∀ s ∈ S, s ≤ X ∧ PrimeAt P s ∧ Function.Injective (values P s) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_injective hi)
  have hlim : Tendsto (fun X : ℕ => (X : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have hl := hlim.eventually (eventually_gt_atTop (2 * (a : ℝ)))
  apply (h.and_eventually (hl.and (eventually_ge_atTop 1))).mono
  rintro X ⟨hX, hlarge, h1⟩
  change 2 * (a : ℝ) < (X : ℝ) ^ η at hlarge
  let T := (good P X).filter (a ≤ ·)
  have ht : (good P X).card ≤ T.card + a := by
    have hs : good P X ⊆ T ∪ range a := by
      intro s hs
      by_cases hsa : a ≤ s
      · exact mem_union_left _ (mem_filter.mpr ⟨hs, hsa⟩)
      · exact mem_union_right _ (mem_range.mpr (lt_of_not_ge hsa))
    simpa only [card_range] using (card_le_card hs).trans (card_union_le _ _)
  obtain ⟨S, hs, hsep, hcard⟩ := select hd T
  have ht' : ((good P X).card : ℝ) ≤ T.card + (a : ℝ) := by exact_mod_cast ht
  have hcard' : (T.card : ℝ) ≤ 3600 * (S.card : ℝ) := by exact_mod_cast hcard
  have hapos : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hpos : 0 < (S.card : ℝ) := by linarith
  have hp : 0 < S.card := by exact_mod_cast hpos
  refine ⟨h1, S, hp, by linarith, hsep, ?_⟩
  intro s hmem
  obtain ⟨hg, hsa⟩ := mem_filter.mp (hs hmem)
  obtain ⟨hIcc, hpr⟩ := mem_filter.mp hg
  exact ⟨(mem_Icc.mp hIcc).2, hpr, ha s hsa⟩

end Fibers
