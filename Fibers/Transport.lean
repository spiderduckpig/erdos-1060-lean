module

public import Fibers.Data
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Fibers
open Polynomial

/-!
# Transport of the polynomial data

An affine change with nonzero slope is invertible over the rationals.
Coprimality of the values is used later. Here it suffices to know the
polynomial identity obtained by clearing each denominator.
-/

theorem step_pos : 0 < step := by decide +kernel

theorem den_pos : ∀ i : Idx, 0 < (row i).den := by decide +kernel

theorem first_exponents : (row 0).a ≠ (row 0).b := by decide +kernel

theorem ratio_pos : 0 < ratioA ∧ 0 < ratioB := by decide +kernel

set_option maxRecDepth 4096 in
private theorem separated :
    ∀ i j : Idx, i ≠ j → (row j).den * (row i).num 0 ≠ (row i).den * (row j).num 0 := by
  decide +kernel

private noncomputable def shiftEquiv (a b : ℚ) (hb : b ≠ 0) : ℚ[X] ≃+* ℚ[X] where
  toFun := compRingHom (C a + C b * X)
  invFun := compRingHom (C b⁻¹ * (X - C a))
  left_inv := by
    intro p
    change (p.comp (C a + C b * X)).comp (C b⁻¹ * (X - C a)) = p
    rw [comp_assoc, add_comp, mul_comp, C_comp, C_comp, X_comp]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul, add_sub_cancel]
    exact comp_X
  right_inv := by
    intro p
    change (p.comp (C b⁻¹ * (X - C a))).comp (C a + C b * X) = p
    rw [comp_assoc, mul_comp, sub_comp, C_comp, X_comp, C_comp, add_sub_cancel_left]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul]
    exact comp_X
  map_mul' := map_mul _
  map_add' := map_add _

private theorem transport {P : Family} (hr : Realizes P) (i : Idx) :
    C ((row i).den : ℚ) * (P i).map (Nat.castRingHom ℚ) =
    ((row i).poly.map (Nat.castRingHom ℚ)).comp (C (base : ℚ) + C (step : ℚ) * X) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨s, rfl⟩
  simp only [Set.mem_ofPred, eval_mul, eval_C, eval_comp, eval_add, eval_X]
  have hev (p : ℕ[X]) (x : ℕ) : (p.map (Nat.castRingHom ℚ)).eval (x : ℚ) = ↑(p.eval x) :=
    eval_map_apply (Nat.castRingHom ℚ) x
  rw [hev, ← Nat.cast_mul, hr, ← Nat.cast_mul step s, ← Nat.cast_add, hev]
  exact congrArg (Nat.cast : ℕ → ℚ) (eval_fromCoeffs (row i).cs _).symm

theorem distinct {P : Family} (hr : Realizes P) : Function.Injective P := by
  intro i j hij
  by_contra h
  apply separated i j h
  have hab : (step : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr step_pos.ne'
  let z : ℚ := -(base : ℚ) / step
  have hz : (base : ℚ) + (step : ℚ) * z = 0 := by
    dsimp [z]
    field_simp
    ring
  have ht (k : Idx) : ((row k).den : ℚ) * ((P k).map (Nat.castRingHom ℚ)).eval z =
      ↑((row k).num 0) := by
    have H := congrArg (eval z) (transport hr k)
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, hz] at H
    rw [H]
    have H' := eval_map_apply (p := (row k).poly) (Nat.castRingHom ℚ) 0
    rw [map_zero, Row.poly, eval_fromCoeffs] at H'
    exact H'
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, Nat.cast_mul, ← ht i, ← ht j, hij, mul_left_comm]

theorem transfer_irreducible {P : Family} (hr : Realizes P) (i : Idx)
    (h : Irreducible ((row i).poly.map (Nat.castRingHom ℚ))) :
    Irreducible ((P i).map (Nat.castRingHom ℚ)) := by
  have hb : (step : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr step_pos.ne'
  have hd : IsUnit (C ((row i).den : ℚ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (den_pos i).ne'))
  have hi := (MulEquiv.irreducible_iff (shiftEquiv base step hb)).mpr h
  rw [← (associated_mul_unit_left _ _ hd).irreducible_iff, mul_comm, transport hr]
  exact hi

private theorem degree_fromCoeffs (cs : List ℕ) : (fromCoeffs cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [fromCoeffs]
  | cons c cs ih =>
    change (C c + X * fromCoeffs cs).natDegree ≤ (c :: cs).length - 1
    rw [add_comm, natDegree_add_C, List.length_cons, Nat.add_sub_cancel]
    cases cs with
    | nil => simp [fromCoeffs]
    | cons d ds =>
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

theorem degree_le_row {P : Family} (hr : Realizes P) (i : Idx) :
    (P i).natDegree ≤ (row i).deg := by
  have hb : (step : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr step_pos.ne'
  have hd : ((row i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (den_pos i).ne'
  have hinj : Function.Injective (Nat.castRingHom ℚ) := Nat.cast_injective
  have ht := congrArg natDegree (transport hr i)
  rw [natDegree_C_mul hd, natDegree_comp, add_comm (C (base : ℚ)), natDegree_add_C,
    natDegree_C_mul hb, natDegree_X, mul_one, natDegree_map_eq_of_injective hinj,
    natDegree_map_eq_of_injective hinj] at ht
  rw [ht]
  exact degree_fromCoeffs (row i).cs

theorem positive_degree (p : ℕ[X]) (hi : Irreducible (p.map (Nat.castRingHom ℚ))) :
    0 < p.natDegree := by
  have hinj : Function.Injective (Nat.castRingHom ℚ) := Nat.cast_injective
  rw [← natDegree_map_eq_of_injective hinj p]
  exact hi.natDegree_pos

end Fibers
