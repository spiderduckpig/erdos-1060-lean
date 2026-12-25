module

public import Fibers.Basic

@[expose] public section

namespace Fibers

open Finset

/-- A factor can divide the other product only through the corresponding index. -/
private theorem factor_dvd_of_prod_eq {S : Finset ℕ} {x y : ℕ → ℕ} {s : ℕ} (hs : s ∈ S)
    (heq : (∏ i ∈ S, x i) = ∏ i ∈ S, y i)
    (hc : ∀ t ∈ S, s ≠ t → (x s).Coprime (y t)) : x s ∣ y s := by
  have h : (x s).Coprime (∏ t ∈ S.erase s, y t) := by
    refine Nat.Coprime.prod_right fun t ht => ?_
    obtain ⟨hne, ht'⟩ := mem_erase.mp ht
    exact hc t ht' hne.symm
  apply h.dvd_of_dvd_mul_right
  rw [mul_prod_erase _ _ hs, ← heq]
  exact dvd_prod_of_mem x hs

/-- Choosing the first entry at exactly half the indices, rounded down, gives a
family of distinct inputs whose values under `H` coincide. -/
theorem many_inputs (S : Finset ℕ) (A B : ℕ → ℕ) (u v K : ℕ)
    (hu : 0 < u) (hv : 0 < v)
    (hp : ∀ s ∈ S, 0 < A s ∧ 0 < B s ∧ A s ≠ B s)
    (hc : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      (A s).Coprime (A t) ∧ (A s).Coprime (B t) ∧
      (B s).Coprime (A t) ∧ (B s).Coprime (B t))
    (hr : ∀ s ∈ S, v * H (A s) = u * H (B s))
    (hb : ∀ s ∈ S, H (A s) ≤ K ∧ H (B s) ≤ K) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ K ^ S.card ∧ 2 ^ S.card ≤ (S.card + 1) * f n := by
  let d := S.card / 2
  let P (T : Finset ℕ) := ∏ s ∈ S, T.piecewise A B s
  have hcop (T U : Finset ℕ) {s : ℕ} (hs : s ∈ S) {t : ℕ} (ht : t ∈ S) (hne : s ≠ t) :
      (T.piecewise A B s).Coprime (U.piecewise A B t) := by
    obtain ⟨haa, hab, hba, hbb⟩ := hc s hs t ht hne
    simp only [piecewise]
    split_ifs <;> assumption
  have hinj : Set.InjOn P {T | T ⊆ S} := by
    intro T hT U hU heq
    ext s
    by_cases hs : s ∈ S
    · have e : T.piecewise A B s = U.piecewise A B s :=
        Nat.dvd_antisymm
          (factor_dvd_of_prod_eq hs heq (fun _ ht => hcop T U hs ht))
          (factor_dvd_of_prod_eq hs heq.symm (fun _ ht => hcop U T hs ht))
      have hmem (V : Finset ℕ) : s ∈ V ↔ V.piecewise A B s = A s := by
        simp [piecewise, ite_eq_left_iff, (hp s hs).2.2.symm]
      rw [hmem T, hmem U, e]
    · exact iff_of_false (fun h => hs (hT h)) (fun h => hs (hU h))
  have hprod (T : Finset ℕ) : H (P T) = ∏ s ∈ S, H (T.piecewise A B s) := by
    unfold P H
    rw [prod_mul_distrib, ArithmeticFunction.isMultiplicative_sigma.map_prod _ S
      (fun _ hs _ ht => hcop T T hs ht)]
  -- Each chosen entry has the same weighted value, whichever alternative was used.
  have hscaled (T : Finset ℕ) (hT : T ∈ S.powersetCard d) :
      (v ^ d * u ^ (S.card - d)) * H (P T) = ∏ s ∈ S, u * H (B s) := by
    obtain ⟨ht, he⟩ := mem_powersetCard.mp hT
    have hw : (∏ s ∈ S, T.piecewise (fun _ => v) (fun _ => u) s) =
        v ^ d * u ^ (S.card - d) := by
      rw [prod_piecewise, inter_eq_right.mpr ht, prod_const, prod_const,
        card_sdiff_of_subset ht, he]
    rw [← hw, hprod, ← prod_mul_distrib]
    refine prod_congr rfl fun s hs => ?_
    by_cases h : s ∈ T <;> simp [piecewise, h, hr s hs]
  have hpos (T : Finset ℕ) : 0 < P T := by
    refine prod_pos fun s hs => ?_
    simp only [piecewise]
    split
    · exact (hp s hs).1
    · exact (hp s hs).2.1
  have hle (T : Finset ℕ) : P T ≤ H (P T) :=
    Nat.le_mul_of_pos_right _ (ArithmeticFunction.sigma_pos 1 _ (hpos T).ne')
  obtain ⟨T₀, hT₀⟩ : (S.powersetCard d).Nonempty :=
    powersetCard_nonempty.mpr (Nat.div_le_self _ _)
  refine ⟨H (P T₀), (hpos T₀).trans_le (hle T₀), ?_, ?_⟩
  · rw [hprod]
    refine prod_le_pow_card _ _ _ fun s hs => ?_
    simp only [piecewise]
    split
    · exact (hb s hs).1
    · exact (hb s hs).2
  · have hf : (S.powersetCard d).card ≤ f (H (P T₀)) := by
      refine card_le_card_of_injOn P ?_ (hinj.mono fun _ h => (mem_powersetCard.mp h).1)
      intro T hT
      have he : H (P T) = H (P T₀) :=
        Nat.mul_left_cancel (Nat.mul_pos (pow_pos hv d) (pow_pos hu _))
          ((hscaled T hT).trans (hscaled T₀ hT₀).symm)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos T, (hle T).trans_eq he⟩, he⟩
    rw [card_powersetCard] at hf
    rw [← Nat.sum_range_choose]
    simpa only [card_range, smul_eq_mul] using
      sum_le_card_nsmul (range (S.card + 1)) (Nat.choose S.card) (f (H (P T₀)))
        (fun k _ => (Nat.choose_le_middle k _).trans hf)

end Fibers
