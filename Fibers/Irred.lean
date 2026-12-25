module

public import Fibers.Data
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-!
# Irreducibility of the sixty numerators

For each row, reduce modulo a small prime preserving the leading term.
A sequence of polynomial identities over the prime field rules out every
possible degree of a small irreducible factor. Gauss's lemma then gives
irreducibility over ℚ.
-/

namespace Fibers

open Polynomial

namespace IrredCert

/-- A factor which becomes a unit must have been constant, since the product
retains its degree. Primitivity then makes it a unit over the integers. -/
private theorem unit_of_reduction {K : Type} [Field K] {φ : ℤ →+* K} {f a b : ℤ[X]}
    (hf : f.IsPrimitive) (hd : (f.map φ).natDegree = f.natDegree)
    (hab : f = a * b) (hu : IsUnit (a.map φ)) : IsUnit a := by
  subst f
  have ha := isPrimitive_of_dvd hf (dvd_mul_right a b)
  have hb := isPrimitive_of_dvd hf (dvd_mul_left b a)
  have h : a.natDegree + b.natDegree ≤ b.natDegree := calc
    _ = (a * b).natDegree := (natDegree_mul ha.ne_zero hb.ne_zero).symm
    _ = ((a * b).map φ).natDegree := hd.symm
    _ ≤ (a.map φ).natDegree + (b.map φ).natDegree := by
      rw [Polynomial.map_mul]
      exact natDegree_mul_le
    _ ≤ b.natDegree := by
      rw [natDegree_eq_zero_of_isUnit hu, zero_add]
      exact natDegree_map_le
  have h0 : a.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h0] at ha ⊢
  exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp ha) _ dvd_rfl)

/-- A degree-preserving irreducible reduction suffices over the rationals.
Remove the content first so this works without a monicity hypothesis. -/
private theorem lift_irreducible {K : Type} [Field K] {φ : ℤ →+* K} {f : ℤ[X]}
    (hd : (f.map φ).natDegree = f.natDegree) (hi : Irreducible (f.map φ)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hc : φ f.content ≠ 0 := by
    intro h
    apply hi.ne_zero
    rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, h, C_0, zero_mul]
  have hc' : (Int.castRingHom ℚ) f.content ≠ 0 := by
    have hn : f.content ≠ 0 := fun h => hc (by rw [h, map_zero])
    simpa using hn
  have hd' : (f.primPart.map φ).natDegree = f.primPart.natDegree := by
    rw [natDegree_primPart, ← hd]
    conv_rhs => rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, natDegree_C_mul hc]
  rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C,
    irreducible_isUnit_mul (isUnit_C.mpr hc.isUnit)] at hi
  rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C,
    irreducible_isUnit_mul (isUnit_C.mpr hc'.isUnit),
    ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart]
  refine ⟨fun h => hi.not_isUnit (h.map (mapRingHom φ)), fun a b hab => ?_⟩
  have hm := hi.isUnit_or_isUnit ((congrArg (Polynomial.map φ) hab).trans (Polynomial.map_mul φ))
  exact hm.imp (unit_of_reduction f.isPrimitive_primPart hd' hab)
    (unit_of_reduction f.isPrimitive_primPart hd' (hab.trans (mul_comm a b)))

/-- Each irreducible divisor of degree d over the prime field divides
X^(p^d) - X. A proper factorization gives such a divisor of at most half
the degree. -/
private theorem irreducible_of_no_small_factor {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hd : 0 < f.natDegree)
    (h : ∀ g : (ZMod p)[X], Irreducible g → g ∣ f → g.natDegree ≤ f.natDegree / 2 →
      ¬g ∣ X ^ (p ^ g.natDegree) - X) : Irreducible f := by
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hd)
    (not_isUnit_of_natDegree_pos _ hd)).mpr
  intro q hq hdeg hqf
  obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hdeg
  obtain ⟨g, hg, hgq⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos _ hpos) hq.ne_zero
  apply h g hg (hgq.trans hqf) ((natDegree_le_of_dvd hgq hq.ne_zero).trans hle)
  have hx := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := g.natDegree)).mp dvd_rfl
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using hx

/-! ### Arithmetic on coefficient lists

Keep coefficients in ℕ until testing equality. The two lists are padded by
zeroes to the same length and reduced entry by entry modulo p. -/

private def plus : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: plus xs ys

private def times (ys : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => plus (ys.map (x * ·)) (0 :: times ys xs)

private def dilate (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => plus [x] (List.replicate p 0 ++ dilate p xs)

private def same (p : ℕ) (xs ys : List ℕ) : Bool :=
  (xs ++ List.replicate ys.length 0).map (· % p) ==
    (ys ++ List.replicate xs.length 0).map (· % p)

private noncomputable def poly (p : ℕ) (cs : List ℕ) : (ZMod p)[X] :=
  (fromCoeffs cs).map (Nat.castRingHom (ZMod p))

variable (p : ℕ)

private theorem poly_nil : poly p [] = 0 := by
  simp [poly, fromCoeffs]

private theorem poly_cons (x : ℕ) (xs : List ℕ) :
    poly p (x :: xs) = C (x : ZMod p) + X * poly p xs := by
  change (C x + X * fromCoeffs xs).map _ = _
  simp [poly]

private theorem poly_plus (xs ys : List ℕ) :
    poly p (plus xs ys) = poly p xs + poly p ys := by
  induction xs generalizing ys with
  | nil => simp [plus, poly_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus, poly_nil]
    | cons y ys =>
      simp only [plus, poly_cons, ih, Nat.cast_add, map_add, mul_add]
      ac_rfl

private theorem poly_scale (x : ℕ) (ys : List ℕ) :
    poly p (ys.map (x * ·)) = C (x : ZMod p) * poly p ys := by
  induction ys with
  | nil => simp [poly_nil]
  | cons y ys ih =>
    simp only [List.map_cons, poly_cons, Nat.cast_mul, map_mul, ih, mul_add]
    rw [mul_left_comm X]

private theorem poly_times (ys xs : List ℕ) :
    poly p (times ys xs) = poly p ys * poly p xs := by
  induction xs with
  | nil => simp [times, poly_nil]
  | cons x xs ih =>
    simp only [times, poly_plus, poly_scale, poly_cons, Nat.cast_zero, C_0, zero_add, ih, mul_add]
    rw [mul_comm (C _), mul_left_comm X]

private theorem poly_shift (n : ℕ) (xs : List ℕ) :
    poly p (List.replicate n 0 ++ xs) = X ^ n * poly p xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, poly_cons, Nat.cast_zero, C_0, zero_add, ih,
      pow_succ', mul_assoc]

private theorem poly_dilate [Fact p.Prime] (xs : List ℕ) :
    poly p (dilate p xs) = poly p xs ^ p := by
  rw [← ZMod.expand_card]
  induction xs with
  | nil => simp [dilate, poly_nil]
  | cons x xs ih =>
    simp only [dilate, poly_plus, poly_cons, poly_nil, mul_zero, add_zero, poly_shift, ih,
      map_add, map_mul, expand_C, expand_X]

private theorem poly_reduce (xs : List ℕ) :
    poly p (xs.map (· % p)) = poly p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, poly_cons, ZMod.natCast_mod, ih]

private theorem poly_pad (xs : List ℕ) (n : ℕ) :
    poly p (xs ++ List.replicate n 0) = poly p xs := by
  induction xs with
  | nil => simpa [poly_nil] using poly_shift p n []
  | cons x xs ih => rw [List.cons_append, poly_cons, poly_cons p x xs, ih]

private theorem poly_same {xs ys : List ℕ} (h : same p xs ys = true) :
    poly p xs = poly p ys := by
  have h' := congrArg (poly p) (eq_of_beq h)
  simpa only [poly_reduce, poly_pad] using h'

/-! ### Frobenius and Bézout witnesses

Starting at y = X, each step gives the remainder r of y^p modulo f and
a Bézout identity for f and r - X. The next step starts at r. -/

private structure Step where
  q : List ℕ
  r : List ℕ
  u : List ℕ
  v : List ℕ

private def checkSteps (f y : List ℕ) : List Step → Bool
  | [] => true
  | s :: ss =>
    same p (dilate p y) (plus (times f s.q) s.r) &&
    same p (plus (times f s.u) (times s.r s.v)) (1 :: s.v) &&
    checkSteps f s.r ss

private theorem checkSteps_sound [Fact p.Prime] (f y : List ℕ) (ss : List Step)
    (h : checkSteps p f y ss = true) (g : (ZMod p)[X]) (hg : g ∣ poly p f)
    (n : ℕ) (hn : 0 < n) (hle : n ≤ ss.length)
    (hx : g ∣ poly p y ^ (p ^ n) - X) : IsUnit g := by
  induction ss generalizing y n with
  | nil => simp at hle; omega
  | cons s ss ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    obtain ⟨⟨hq, hu⟩, ht⟩ := h
    have hdiv : g ∣ poly p y ^ p - poly p s.r := by
      rw [← poly_dilate, poly_same p hq, poly_plus, poly_times, add_sub_cancel_right]
      exact dvd_mul_of_dvd_left hg _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ', pow_mul] at hx
    have hr : g ∣ poly p s.r ^ (p ^ k) - X := by
      simpa only [sub_sub_sub_cancel_left] using
        dvd_sub hx (hdiv.trans (sub_dvd_pow_sub_pow _ _ (p ^ k)))
    cases k with
    | zero =>
      rw [pow_zero, pow_one] at hr
      have hb := poly_same p hu
      rw [poly_plus, poly_times, poly_times, poly_cons, Nat.cast_one, C_1] at hb
      apply isUnit_of_dvd_one
      have h1 := dvd_add (dvd_mul_of_dvd_left hg (poly p s.u))
        (dvd_mul_of_dvd_left hr (poly p s.v))
      rwa [sub_mul, ← add_sub_assoc, hb, add_sub_cancel_right] at h1
    | succ k =>
      exact ih s.r ht _ (Nat.succ_pos _) (Nat.le_of_succ_le_succ hle) hr

private theorem coeff_list (cs : List ℕ) (n : ℕ) :
    (fromCoeffs cs).coeff n = (cs[n]?).getD 0 := by
  induction cs generalizing n with
  | nil => simp [fromCoeffs]
  | cons c cs ih =>
    change (C c + X * fromCoeffs cs).coeff n = _
    cases n <;> simp [coeff_X_mul, ih]

private theorem degree_list {R : Type} [Semiring R] (φ : ℕ →+* R) (cs : List ℕ)
    (h : φ ((cs[cs.length - 1]?).getD 0) ≠ 0) :
    ((fromCoeffs cs).map φ).natDegree = cs.length - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_map, coeff_list, List.getElem?_eq_none (by omega)]
    exact map_zero φ
  · rwa [coeff_map, coeff_list]

private theorem map_int (R : Type) [CommRing R] (f : ℕ[X]) :
    (f.map (Nat.castRingHom ℤ)).map (Int.castRingHom R) = f.map (Nat.castRingHom R) := by
  rw [map_map, Subsingleton.elim ((Int.castRingHom R).comp (Nat.castRingHom ℤ)) (Nat.castRingHom R)]

private structure Certificate where
  prime : ℕ
  steps : List Step

private def check (cs : List ℕ) (w : Certificate) : Bool :=
  let d := cs.length - 1
  decide w.prime.Prime &&
  decide (0 < d) &&
  decide (¬w.prime ∣ (cs[d]?).getD 0) &&
  decide (d / 2 ≤ w.steps.length) &&
  checkSteps w.prime cs [0, 1] w.steps

private theorem check_sound (cs : List ℕ) (w : Certificate) (hw : check cs w = true) :
    Irreducible ((fromCoeffs cs).map (Nat.castRingHom ℚ)) := by
  obtain ⟨p, ss⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hp, hd⟩, hlead⟩, hlen⟩, hs⟩ := hw
  have : Fact p.Prime := ⟨hp⟩
  have hpdeg : (poly p cs).natDegree = cs.length - 1 := by
    apply degree_list
    exact fun h => hlead ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hideg : ((fromCoeffs cs).map (Nat.castRingHom ℤ)).natDegree = cs.length - 1 := by
    apply degree_list
    apply Int.natCast_ne_zero.mpr
    intro h
    apply hlead
    rw [h]
    exact dvd_zero _
  rw [← map_int]
  apply lift_irreducible (φ := Int.castRingHom (ZMod p))
  · rw [map_int, hideg]
    exact hpdeg
  rw [map_int]
  change Irreducible (poly p cs)
  apply irreducible_of_no_small_factor (by rwa [hpdeg])
  intro g hg hgf hle hx
  apply hg.not_isUnit
  rw [hpdeg] at hle
  apply checkSteps_sound p cs [0, 1] ss hs g hgf _ hg.natDegree_pos (hle.trans hlen)
  simpa [poly_cons, poly_nil] using hx

/-! ### Certificates in row order -/

private def witnesses : List Certificate := [
  ⟨3, [⟨[1, 2], [2, 2], [2], [1, 2]⟩]⟩,
  ⟨3, [⟨[0, 2], [0, 2], [2], [0, 2]⟩]⟩,
  ⟨19, [
    ⟨[15, 10, 1, 15, 3, 0, 1, 5, 13, 6, 7, 8, 8, 9, 5, 5], [4, 6, 7, 16], [7, 10, 18], [8, 9,
      1, 5]⟩,
    ⟨[13, 6, 10, 16, 16, 7, 13, 16, 10, 1, 2, 13, 2, 11, 14, 15, 17, 11, 3, 3, 4, 11, 3, 12,
      1, 10, 3, 14, 1, 9, 15, 8, 10, 2, 15, 0, 16, 7, 12, 8, 16, 12, 10, 0, 16, 4, 18, 1, 17,
      14, 14, 11, 4, 4], [10, 18], [13], [14, 9, 9, 7]⟩]⟩,
  ⟨7, [
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 1], [1, 5, 2, 0, 4, 6, 6], [6, 4, 3, 6, 0, 0, 0, 2]⟩,
    ⟨[5, 2, 1, 6, 3, 2, 4, 4, 4, 3, 4, 2, 0, 5, 6, 6, 3, 2, 2, 1, 2, 4, 3, 3, 5, 4, 5, 5, 5,
      3, 6, 1, 3, 1, 1, 6, 4, 1, 0, 5, 4, 4], [2, 0, 5, 3, 0, 0, 0, 5], [2, 3, 1, 6, 1, 2,
      2], [3, 6, 0, 4, 4, 2, 0, 2]⟩,
    ⟨[0, 4, 0, 5, 0, 5, 1, 3, 4, 4, 6, 4, 5, 2, 2, 2, 1, 3, 3, 5, 3, 6, 1, 1, 4, 6, 4, 4, 4,
      1, 2, 5, 1, 5, 5, 2, 6, 5, 0, 4, 6, 6], [2, 3, 3, 0, 1, 4, 0, 2], [2, 4, 6, 3, 3, 3,
      3], [3, 1, 3, 2, 3, 5, 0, 4]⟩,
    ⟨[0, 1, 6, 4, 5, 4, 5, 1, 2, 3, 1, 2, 0, 3, 3, 0, 3, 1, 0, 3, 5, 4, 1, 3, 3, 0, 5, 5, 3,
      6, 5, 2, 6, 2, 2, 5, 1, 2, 0, 3, 1, 1], [2, 6], [3], [6, 1, 2, 6, 2, 1, 0, 3]⟩]⟩,
  ⟨7, [
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 6, 1, 2, 6], [3, 2, 1, 6, 0, 0, 0, 2]⟩,
    ⟨[0, 2, 0, 4, 6, 2, 0, 0, 1, 2, 4, 1, 2, 4, 4, 5, 2, 5, 3, 3, 5, 1, 6, 2, 3, 4, 2, 6, 2,
      0, 5, 6, 2, 4, 5, 1, 1, 2, 4, 3, 6, 4], [0, 6, 4, 3, 0, 0, 0, 5], [2, 1, 6, 4, 0, 3,
      2], [0, 5, 1, 1, 6, 2, 0, 2]⟩,
    ⟨[3, 0, 2, 5, 6, 4, 3, 3, 1, 2, 4, 0, 0, 4, 6, 4, 3, 4, 1, 1, 4, 5, 2, 3, 1, 6, 3, 2, 3,
      0, 4, 2, 3, 6, 4, 5, 5, 3, 6, 1, 2, 6], [2, 6, 3, 1, 5, 4, 0, 2], [4, 0, 2, 4, 5, 1,
      3], [3, 0, 0, 5, 1, 5, 0, 4]⟩,
    ⟨[5, 1, 1, 5, 6, 6, 4, 1, 6, 4, 5, 3, 3, 5, 0, 1, 6, 5, 1, 3, 1, 6, 2, 5, 1, 6, 0, 0, 4,
      0, 3, 5, 4, 1, 3, 2, 2, 4, 1, 6, 5, 1], [3, 6], [3], [1, 5, 0, 1, 3, 1, 0, 3]⟩]⟩,
  ⟨5, [
    ⟨[0, 4], [0, 3, 0, 1], [2, 0, 2], [0, 1, 0, 2]⟩,
    ⟨[0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 4], [0, 4], [2], [0, 1, 0, 4]⟩]⟩,
  ⟨11, [
    ⟨[3, 10, 10, 7, 3, 4, 5, 3], [7, 7, 9, 6], [10], [4, 8]⟩,
    ⟨[6, 1, 2, 1, 10, 4, 9, 3, 2, 10, 10, 0, 8, 2, 6, 5, 1, 1, 5, 1, 1, 9, 7, 5, 5, 9, 7, 2,
      8, 7], [10, 10], [10], [5, 9, 8, 9]⟩]⟩,
  ⟨5, [
    ⟨[3, 4], [2, 0, 1, 1], [0, 3, 2], [3, 0, 2, 2]⟩,
    ⟨[1, 4, 0, 0, 3, 3, 3, 2, 2, 4, 3, 4], [1, 4], [2], [4, 4, 4, 4]⟩]⟩,
  ⟨5, [⟨[0, 4], [0, 2], [3], [0, 0, 0, 3]⟩,
    ⟨[0, 3], [0, 4], [3], [0, 0, 0, 1]⟩]⟩,
  ⟨5, [⟨[3, 4], [2, 2], [3], [4, 1, 3, 3]⟩,
    ⟨[1, 3], [1, 4], [3], [3, 2, 1, 1]⟩]⟩,
  ⟨5, [
    ⟨[0, 4], [0, 3, 0, 4], [2, 0, 3], [0, 4, 0, 2]⟩,
    ⟨[0, 2, 0, 4, 0, 3, 0, 4, 0, 4, 0, 1], [0, 4], [2], [0, 4, 0, 4]⟩]⟩,
  ⟨5, [
    ⟨[3, 4], [1, 1, 4, 4], [4, 2, 3], [4, 3, 2, 2]⟩,
    ⟨[0, 2, 4, 3, 3, 1, 3, 0, 2, 4, 2, 1], [1, 4], [2], [0, 2, 4, 4]⟩]⟩,
  ⟨3, [
    ⟨[], [0, 0, 0, 1], [2], [2, 1]⟩,
    ⟨[2, 1, 2, 2, 1, 1], [2, 2], [2], [0, 2, 0, 1]⟩]⟩,
  ⟨3, [
    ⟨[], [0, 0, 0, 1], [2], [0, 1]⟩,
    ⟨[0, 2, 0, 1, 0, 1], [0, 2], [2], [0, 2, 0, 1]⟩]⟩,
  ⟨3, [⟨[1, 2], [2, 2], [2], [1, 2]⟩]⟩,
  ⟨3, [⟨[0, 2], [0, 2], [2], [0, 2]⟩]⟩,
  ⟨17, [
    ⟨[7, 8, 1, 2, 7, 0, 6, 15, 10, 11, 12, 10, 3, 13], [9, 3, 6, 5], [13, 6, 16], [16, 0, 3,
      11]⟩,
    ⟨[9, 3, 5, 0, 0, 4, 8, 6, 10, 8, 1, 3, 5, 10, 11, 2, 11, 14, 11, 0, 5, 5, 3, 5, 10, 14,
      2, 7, 12, 3, 16, 8, 6, 2, 1, 6, 5, 10, 1, 0, 13, 7, 16, 4, 9, 16, 15, 14], [6, 16],
      [5], [15, 5, 12, 10]⟩]⟩,
  ⟨7, [
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 1], [3, 4, 5], [2, 6, 2, 4]⟩,
    ⟨[2, 3, 5, 5, 1, 5, 3, 1, 2, 1, 5, 2, 2, 0, 5, 0, 4, 6, 2, 3, 4, 3, 1, 6, 2, 1, 2, 2, 4,
      5, 1, 6, 0, 1, 1, 3, 4, 2, 6, 0, 4, 4], [4, 4, 6, 1, 3, 5, 0, 6], [0, 1, 0, 3, 1], [2,
      6, 1, 6, 4, 2]⟩,
    ⟨[5, 1, 4, 3, 5, 6, 6, 1, 1, 6, 1, 3, 1, 3, 3, 2, 0, 0, 5, 0, 6, 5, 5, 4, 0, 6, 4, 4, 3,
      2, 6, 1, 0, 6, 6, 4, 3, 5, 1, 0, 3, 3], [0, 4, 1, 4, 2, 1, 0, 3], [3, 3, 3, 1, 6, 5,
      5], [1, 6, 1, 4, 2, 1, 0, 6]⟩,
    ⟨[1, 0, 2, 6, 0, 2, 4, 5, 5, 5, 4, 0, 5, 6, 4, 6, 3, 1, 6, 4, 0, 5, 0, 6, 5, 3, 3, 3, 5,
      1, 3, 4, 0, 3, 3, 2, 5, 6, 4, 0, 5, 5], [2, 6], [5], [2, 3, 0, 3, 3, 5, 0, 5]⟩]⟩,
  ⟨7, [
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 1], [4, 6, 5], [6, 0, 3, 4]⟩,
    ⟨[6, 4, 5, 2, 3, 3, 5, 3, 5, 3, 1, 2, 3, 0, 1, 6, 6, 1, 6, 4, 1, 2, 0, 6, 3, 3, 1, 3, 2,
      6, 4, 5, 1, 4, 5, 2, 0, 4, 6, 5, 6, 4], [2, 1, 1, 4, 1, 5, 0, 6], [4, 1, 4, 1, 1], [0,
      2, 6, 3, 6, 2]⟩,
    ⟨[4, 1, 2, 4, 4, 5, 6, 3, 1, 5, 1, 6, 2, 1, 4, 3, 4, 2, 4, 1, 0, 1, 0, 0, 6, 1, 1, 3, 5,
      1, 3, 2, 6, 3, 2, 5, 0, 3, 1, 2, 1, 3], [1, 4, 2, 6, 3, 1, 0, 3], [1, 1, 5, 3, 0, 4,
      5], [6, 6, 2, 6, 3, 1, 0, 6]⟩,
    ⟨[6, 5, 1, 2, 5, 3, 0, 1, 5, 2, 1, 0, 2, 0, 4, 3, 6, 5, 6, 6, 6, 1, 0, 1, 1, 0, 2, 6, 6,
      4, 5, 1, 3, 5, 1, 6, 0, 5, 4, 1, 4, 5], [3, 6], [5], [4, 4, 6, 6, 1, 5, 0, 5]⟩]⟩,
  ⟨5, [
    ⟨[0, 4], [0, 3, 0, 1], [2, 0, 2], [0, 1, 0, 2]⟩,
    ⟨[0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 4], [0, 4], [2], [0, 1, 0, 4]⟩]⟩,
  ⟨7, [
    ⟨[1, 3, 1, 2], [5, 1, 3, 6], [0, 5, 1], [3, 5, 2, 4]⟩,
    ⟨[5, 4, 2, 1, 6, 0, 5, 1, 4, 4, 1, 5, 2, 2, 6, 4, 6, 5], [2, 6], [6], [5, 5, 6, 5]⟩]⟩,
  ⟨5, [
    ⟨[3, 4], [2, 0, 1, 1], [0, 3, 2], [3, 0, 2, 2]⟩,
    ⟨[1, 4, 0, 0, 3, 3, 3, 2, 2, 4, 3, 4], [1, 4], [2], [4, 4, 4, 4]⟩]⟩,
  ⟨5, [⟨[0, 4], [0, 2], [3], [0, 0, 0, 3]⟩,
    ⟨[0, 3], [0, 4], [3], [0, 0, 0, 1]⟩]⟩,
  ⟨5, [⟨[3, 4], [2, 2], [3], [4, 1, 3, 3]⟩,
    ⟨[1, 3], [1, 4], [3], [3, 2, 1, 1]⟩]⟩,
  ⟨5, [
    ⟨[0, 4], [0, 3, 0, 4], [2, 0, 3], [0, 4, 0, 2]⟩,
    ⟨[0, 2, 0, 4, 0, 3, 0, 4, 0, 4, 0, 1], [0, 4], [2], [0, 4, 0, 4]⟩]⟩,
  ⟨5, [
    ⟨[3, 4], [1, 1, 4, 4], [4, 2, 3], [4, 3, 2, 2]⟩,
    ⟨[0, 2, 4, 3, 3, 1, 3, 0, 2, 4, 2, 1], [1, 4], [2], [0, 2, 4, 4]⟩]⟩,
  ⟨3, [
    ⟨[], [0, 0, 0, 1], [2], [2, 1]⟩,
    ⟨[2, 1, 2, 2, 1, 1], [2, 2], [2], [0, 2, 0, 1]⟩]⟩,
  ⟨3, [
    ⟨[], [0, 0, 0, 1], [2], [0, 1]⟩,
    ⟨[0, 2, 0, 1, 0, 1], [0, 2], [2], [0, 2, 0, 1]⟩]⟩,
  ⟨11, [⟨[9, 1, 7, 10, 2, 4, 2, 2, 5, 6], [10, 10], [10], [5, 10]⟩]⟩,
  ⟨11, [⟨[9, 1, 7, 10, 2, 4, 2, 2, 5, 6], [10, 10], [10], [5, 10]⟩]⟩,
  ⟨11, [⟨[0, 10, 0, 9, 0, 7, 0, 3, 0, 6], [0, 10], [10], [0, 10]⟩]⟩,
  ⟨11, [⟨[0, 10, 0, 9, 0, 7, 0, 3, 0, 6], [0, 10], [10], [0, 10]⟩]⟩,
  ⟨3, [⟨[2, 2], [1, 2], [2], [2, 2]⟩]⟩,
  ⟨3, [⟨[2, 2], [1, 2], [2], [2, 2]⟩]⟩,
  ⟨3, [⟨[2, 2], [1, 2], [2], [2, 2]⟩]⟩,
  ⟨3, [⟨[2, 2], [1, 2], [2], [2, 2]⟩]⟩,
  ⟨11, [⟨[5, 3, 1, 2, 6, 3, 5, 6, 4, 6], [8, 10], [2], [3, 2]⟩]⟩,
  ⟨7, [⟨[5, 3, 0, 4, 2, 4], [4, 6], [1], [5, 1]⟩]⟩,
  ⟨11, [⟨[10, 10, 0, 2, 4, 4, 0, 3, 6, 6], [1, 10], [2], [10, 2]⟩]⟩,
  ⟨7, [⟨[0, 1, 0, 5, 0, 4], [0, 6], [1], [0, 1]⟩]⟩,
  ⟨13, [⟨[10, 5, 12, 11, 8, 10, 4, 6, 8, 6, 6, 7], [12, 12], [4], [2, 4]⟩]⟩,
  ⟨13, [⟨[9, 3, 5, 12, 6, 1, 4, 1, 1, 3, 6, 7], [12, 12], [3], [8, 3]⟩]⟩,
  ⟨13, [⟨[7, 2, 2, 1, 2, 6, 10, 12, 3, 2, 9, 7], [5, 12], [4], [3, 4]⟩]⟩,
  ⟨13, [⟨[4, 1, 1, 4, 6, 0, 7, 9, 12, 12, 9, 7], [5, 12], [3], [12, 3]⟩]⟩,
  ⟨5, [⟨[4, 0, 1, 4], [4, 4], [2], [2, 4]⟩]⟩,
  ⟨5, [⟨[4, 0, 1, 4], [4, 4], [2], [2, 4]⟩]⟩,
  ⟨5, [⟨[4, 0, 1, 1], [1, 4], [3], [3, 4]⟩]⟩,
  ⟨5, [⟨[4, 0, 1, 1], [1, 4], [3], [3, 4]⟩]⟩,
  ⟨5, [⟨[4, 4, 3, 4], [2, 4], [2], [1, 4]⟩]⟩,
  ⟨5, [⟨[4, 4, 3, 4], [2, 4], [2], [1, 4]⟩]⟩,
  ⟨5, [⟨[0, 3, 0, 1], [0, 4], [3], [0, 4]⟩]⟩,
  ⟨5, [⟨[0, 3, 0, 1], [0, 4], [3], [0, 4]⟩]⟩,
  ⟨3, [⟨[1, 2], [2, 2], [2], [1, 2]⟩]⟩,
  ⟨3, [⟨[1, 2], [2, 2], [2], [1, 2]⟩]⟩,
  ⟨3, [⟨[1, 2], [2, 2], [2], [1, 2]⟩]⟩,
  ⟨3, [⟨[1, 2], [2, 2], [2], [1, 2]⟩]⟩,
  ⟨3, [⟨[0, 2], [0, 2], [2], [0, 2]⟩]⟩,
  ⟨3, [⟨[0, 2], [0, 2], [2], [0, 2]⟩]⟩,
  ⟨3, [⟨[0, 2], [0, 2], [2], [0, 2]⟩]⟩,
  ⟨3, [⟨[0, 2], [0, 2], [2], [0, 2]⟩]⟩
]

private def witness (i : Idx) : Certificate :=
  witnesses.getD i.val ⟨0, []⟩

private theorem checked :
    (List.finRange 60).all (fun i => check (row i).cs (witness i)) = true := by
  decide +kernel

end IrredCert

/-- The sixty numerator polynomials are irreducible over the rationals. -/
theorem row_irreducible (i : Idx) : Irreducible ((row i).poly.map (Nat.castRingHom ℚ)) :=
  IrredCert.check_sound (row i).cs (IrredCert.witness i)
    ((List.all_eq_true.mp IrredCert.checked) i (List.mem_finRange i))

end Fibers
