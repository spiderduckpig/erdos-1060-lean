module

public import Fibers.Data
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# The common progression and local admissibility

The Horner recurrence separates the value at the base from a multiple of the
step, with a polynomial quotient over the naturals. At primes dividing the
step it suffices to use the parameter zero. At every other prime the product
of the numerators has degree strictly less than the size of the field.
-/

namespace Fibers

open Polynomial

private theorem horner_shift (a d : ℕ) (cs : List ℕ) :
    ∃ Q : ℕ[X], ∀ s : ℕ, horner cs (a + d * s) = horner cs a + d * Q.eval s := by
  induction cs with
  | nil => exact ⟨0, by simp [horner]⟩
  | cons c cs ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨C a * Q + X * (C (horner cs a) + C d * Q), fun s => ?_⟩
    change c + (a + d * s) * horner cs (a + d * s) = c + a * horner cs a + _
    rw [hQ]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    ring

private theorem row_arithmetic : ∀ i : Idx,
    0 < (row i).den ∧ (row i).den ∣ step ∧ (row i).den ∣ (row i).num base ∧
    Nat.Coprime ((row i).num base / (row i).den) step := by
  decide +kernel

private theorem small_factorial : Nat.factorial 184 ∣ step := by
  decide +kernel

private theorem realize_row (i : Idx) :
    ∃ P : ℕ[X], ∀ s : ℕ, (row i).den * P.eval s = (row i).num (base + step * s) := by
  obtain ⟨Q, hQ⟩ := horner_shift base step (row i).cs
  obtain ⟨_, hd, hb, _⟩ := row_arithmetic i
  refine ⟨C ((row i).num base / (row i).den) + C (step / (row i).den) * Q, fun s => ?_⟩
  rw [eval_add, eval_mul, eval_C, eval_C, Nat.mul_add, ← Nat.mul_assoc,
    Nat.mul_div_cancel' hb, Nat.mul_div_cancel' hd]
  exact (hQ s).symm

/-- Horner construction recovers the listed coefficients, extended by zero. -/
theorem coeff_fromCoeffs (cs : List ℕ) (n : ℕ) :
    (fromCoeffs cs).coeff n = (cs[n]?).getD 0 := by
  induction cs generalizing n with
  | nil => simp [fromCoeffs]
  | cons c cs ih =>
    change (C c + X * fromCoeffs cs).coeff n = _
    cases n with
    | zero => simp
    | succ n => simp [coeff_X_mul, ih]

private theorem row_degree_le (i : Idx) : (row i).poly.natDegree ≤ (row i).deg := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h : (row i).cs.length ≤ n := by unfold Row.deg at hn; omega
  rw [Row.poly, coeff_fromCoeffs, List.getElem?_eq_none h]
  rfl

private theorem degree_sum : ∑ i : Idx, (row i).deg = 184 := by
  rw [← Fin.sum_ofFn]
  decide +kernel

private theorem top_bounds : ∀ i : Idx, 0 < ((row i).cs[(row i).deg]?).getD 0 ∧
    ((row i).cs[(row i).deg]?).getD 0 ≤ 16 := by
  decide +kernel

/-- Each numerator has the degree specified by the length of its list. -/
theorem row_natDegree (i : Idx) : (row i).poly.natDegree = (row i).deg := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (row_degree_le i)
  rw [Row.poly, coeff_fromCoeffs]
  exact (top_bounds i).1.ne'

private theorem reduction_ne_zero (p : ℕ) (hp : 184 < p) (i : Idx) :
    (row i).poly.map (Nat.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hc := congrArg (fun F : Polynomial (ZMod p) => F.coeff (row i).deg) h
  rw [coeff_map, Row.poly, coeff_fromCoeffs, coeff_zero, Nat.coe_castRingHom,
    ZMod.natCast_eq_zero_iff] at hc
  obtain ⟨hpos, hle⟩ := top_bounds i
  exact Nat.not_dvd_of_pos_of_lt hpos (hle.trans_lt (by omega)) hc

private theorem good_residue (p : ℕ) [Fact p.Prime] (hp : 184 < p) :
    ∃ x : ZMod p, ∀ i, ((row i).poly.map (Nat.castRingHom (ZMod p))).eval x ≠ 0 := by
  let g : Idx → Polynomial (ZMod p) := fun i => (row i).poly.map (Nat.castRingHom (ZMod p))
  have hprod : ∏ i, g i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => reduction_ne_zero p hp i
  have hd : (∏ i, g i).natDegree < p := calc
    _ ≤ ∑ i, (g i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i, (row i).deg := Finset.sum_le_sum fun i _ => natDegree_map_le.trans (row_natDegree i).le
    _ = 184 := degree_sum
    _ < p := hp
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_natDegree_lt_card _ hprod (by
    rw [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]
    exact hd)
  rw [eval_prod, Finset.prod_ne_zero_iff] at hx
  exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩

private theorem noFixed_of_realizes {P : Family} (hP : Realizes P) : NoFixed P := by
  intro p hp
  by_cases hdiv : p ∣ step
  · refine ⟨0, fun i h => ?_⟩
    obtain ⟨hd, _, _, hc⟩ := row_arithmetic i
    have he := hP i 0
    rw [mul_zero, add_zero] at he
    rw [← he, Nat.mul_div_cancel_left _ hd] at hc
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc h hdiv)
  have : Fact p.Prime := ⟨hp⟩
  have hlarge : 184 < p :=
    lt_of_not_ge fun h => hdiv ((Nat.dvd_factorial hp.pos h).trans small_factorial)
  obtain ⟨x, hx⟩ := good_residue p hlarge
  have hstep : (step : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hdiv
  obtain ⟨s, hs⟩ := ZMod.natCast_zmod_surjective ((x - (base : ZMod p)) / (step : ZMod p))
  have he : (Nat.castRingHom (ZMod p)) (base + step * s) = x := by
    rw [Nat.coe_castRingHom, Nat.cast_add, Nat.cast_mul, hs, mul_div_cancel₀ _ hstep,
      add_comm, sub_add_cancel]
  refine ⟨s, fun i h => hx i ?_⟩
  rw [← he, eval_map, eval₂_at_apply, Nat.coe_castRingHom, Row.poly, eval_fromCoeffs,
    ZMod.natCast_eq_zero_iff]
  change p ∣ (row i).num (base + step * s)
  rw [← hP]
  exact dvd_mul_of_dvd_right h _

/-- The progression gives integral polynomials with no fixed prime divisor of their product. -/
theorem local_witness : ∃ P : Family, Realizes P ∧ NoFixed P := by
  choose P hP using realize_row
  exact ⟨P, hP, noFixed_of_realizes hP⟩

end Fibers
