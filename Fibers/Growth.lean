module

public import Fibers.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Fibers

open Filter Real

private theorem log_nat_atTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The pigeonhole factor costs only `log (m + 1) = o(m)` in the logarithm. -/
private theorem count_bound {a : ℝ} (ha : a < log 2) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ^ m ≤ (m + 1) * f n →
      a * m ≤ log (f n) ∧ log (f n) ≤ log n := by
  have ht : Tendsto (fun m : ℕ => (↑(m + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht
  filter_upwards [hr.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    eventually_gt_atTop 0] with m hm hm0
  simp [add_assoc] at hm
  have hl := (div_lt_iff₀ (show (0 : ℝ) < m by positivity)).mp hm
  intro n hn
  have hf : 0 < (f n : ℝ) := by
    by_contra! h
    have hz : f n = 0 := by exact_mod_cast le_antisymm h (by positivity)
    rw [hz, mul_zero] at hn
    exact (not_le_of_gt (by positivity)) hn
  have hn' : (2 : ℝ) ^ m ≤ ((m : ℝ) + 1) * f n := by exact_mod_cast hn
  have hlog := log_le_log (by positivity) hn'
  rw [log_pow, log_mul (by positivity) hf.ne'] at hlog
  refine ⟨by linarith only [hl, hlog], log_le_log hf ?_⟩
  have hcard : f n ≤ n := by
    unfold f
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hcard

/-- Once the leading coefficients have a strict gap, the fixed constants disappear. -/
private theorem log_comparison (C : ℕ) {a d η : ℝ} (h : d * 248 < a * η) :
    ∀ᶠ X : ℕ in atTop,
      d * (log C + 248 * log X) < a * (log a + η * log X - log 7200) := by
  filter_upwards [log_nat_atTop.eventually_gt_atTop
    ((d * log C - a * (log a - log 7200)) / (a * η - d * 248))] with X hX
  linarith only [(div_lt_iff₀ (sub_pos.mpr h)).mp hX]

/-- A power count and the degree bound imply the normalized lower bound with no loss
in the leading constant. -/
theorem from_counts (C : ℕ) (hC : 0 < C) (η : ℝ) (he : 0 < η)
    (h : ∃ᶠ X : ℕ in atTop, ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
      (X : ℝ) ^ η ≤ 7200 * (m : ℝ) ∧ n ≤ (C * X ^ 248) ^ m ∧
      2 ^ m ≤ (m + 1) * f n) : Growth (η * Real.log 2 / 248) := by
  intro d hd N
  -- Choose a lower bound a for log(f n) / m with room in the leading coefficient.
  let r := max d 0
  have hr : 0 ≤ r := le_max_right _ _
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hr' : r < η * log 2 / 248 := max_lt hd (by positivity)
  have hgap : r * 248 / η < log 2 := by
    rw [div_lt_iff₀ he, mul_comm (log 2)]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 248)).mp hr'
  obtain ⟨a, hra, ha2⟩ := exists_between hgap
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hra
  have hcomp := log_comparison C ((div_lt_iff₀ he).mp hra)
  -- Force m large enough both for the count estimate and for n to exceed the cutoff.
  have ht : Tendsto (fun m : ℕ => a * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((count_bound ha2).and (ht.eventually_ge_atTop (↑(max N 3) : ℝ)))
  have htX : Tendsto (fun X : ℕ => (X : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨X, ⟨m, n, hm, hn, hmany, hsize, hf⟩, hlarge, hcmp, hX⟩ :=
    (h.and_eventually ((htX.eventually_ge_atTop (7200 * (M : ℝ))).and
      (hcomp.and (eventually_gt_atTop 0)))).exists
  have hmM : M ≤ m := by
    exact_mod_cast le_of_mul_le_mul_left (hlarge.trans hmany) (by norm_num : (0 : ℝ) < 7200)
  obtain ⟨hcount, hcut⟩ := hM m hmM
  obtain ⟨hfm, hfn⟩ := hcount n hf
  have hmn := hfm.trans hfn
  have hcut' : (↑(max N 3) : ℝ) ≤ log n := hcut.trans hmn
  have hN : max N 3 ≤ n := by exact_mod_cast hcut'.trans (log_le_self (by positivity))
  refine ⟨n, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN, ?_⟩
  have hll : 0 ≤ log (log n) := by
    apply log_nonneg
    exact le_trans (by exact_mod_cast (show 1 ≤ max N 3 by omega)) hcut'
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  -- Since f n ≤ n, the same count supplies a lower bound for the second logarithm.
  have hlower : log a + η * log X - log 7200 ≤ log (log n) := by
    have hx := log_le_log (rpow_pos_of_pos hX0 η) hmany
    rw [log_rpow hX0, log_mul (by norm_num) hm0.ne'] at hx
    have hy := log_le_log (mul_pos ha hm0) hmn
    rw [log_mul ha.ne' hm0.ne'] at hy
    linarith only [hx, hy]
  have hupper : log n ≤ m * (log C + 248 * log X) := by
    have hs : (n : ℝ) ≤ ((C : ℝ) * (X : ℝ) ^ 248) ^ m := by exact_mod_cast hsize
    have hs' := log_le_log (Nat.cast_pos.mpr hn) hs
    rw [log_pow, log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at hs'
    exact hs'
  calc
    d * log n ≤ r * log n := mul_le_mul_of_nonneg_right (le_max_left _ _) (log_natCast_nonneg n)
    _ ≤ r * (m * (log C + 248 * log X)) := mul_le_mul_of_nonneg_left hupper hr
    _ = m * (r * (log C + 248 * log X)) := mul_left_comm _ _ _
    _ < m * (a * (log a + η * log X - log 7200)) := mul_lt_mul_of_pos_left hcmp hm0
    _ = a * m * (log a + η * log X - log 7200) := by ring
    _ ≤ a * m * log (log n) := mul_le_mul_of_nonneg_left hlower (mul_pos ha hm0).le
    _ ≤ log (f n) * log (log n) := mul_le_mul_of_nonneg_right hfm hll

/-- Every fixed polylogarithmic bound implies the first proposed bound. -/
private theorem upperOne_of_upperTwo (h : UpperTwo) : UpperOne := by
  obtain ⟨A, C, hA, _, hub⟩ := h
  intro ε hε
  have hsmall := ((isLittleO_log_id_atTop.const_mul_left (log A)).add
    ((isLittleO_pow_log_id_atTop (n := 2)).const_mul_left C)).def hε
  filter_upwards [hub, log_nat_atTop.eventually hsmall, log_nat_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop 0] with n hn hs hln hn0
  have hln0 := zero_lt_one.trans hln
  change ‖log A * log (log n) + C * log (log n) ^ 2‖ ≤ ε * ‖log n‖ at hs
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hln0.le] at hs
  have hx := (le_abs_self _).trans hs
  refine hn.trans ((log_le_log_iff (by positivity) (by positivity)).mp ?_)
  rw [log_mul hA.ne' (by positivity), log_rpow hln0, log_rpow (by positivity),
    div_mul_eq_mul_div]
  exact (le_div_iff₀ (log_pos hln)).mpr (by linarith only [hx])

theorem exclude_bounds (c : ℝ) (hc : 0 < c) (h : Growth c) : ¬ UpperOne ∧ ¬ UpperTwo := by
  have h₁ : ¬ UpperOne := by
    intro hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hu (c / 2) (half_pos hc)).and (log_nat_atTop.eventually_gt_atTop 1))
    obtain ⟨n, hn, hn3, hgt⟩ := h _ (half_lt_self hc) N
    obtain ⟨hbound, hpos⟩ := hN n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hf : 0 < (f n : ℝ) := by
      by_contra! hf
      rw [le_antisymm hf (by positivity), log_zero, zero_mul] at hgt
      exact hgt.not_ge (mul_nonneg (half_pos hc).le (log_natCast_nonneg n))
    have hlog := log_le_log hf hbound
    rw [log_rpow hn0, div_mul_eq_mul_div] at hlog
    exact hgt.not_ge ((le_div_iff₀ (log_pos hpos)).mp hlog)
  exact ⟨h₁, fun h₂ => h₁ (upperOne_of_upperTwo h₂)⟩

/-- A Bateman–Horn lower bound for sixty simultaneous primes yields every exponent below one. -/
theorem lower_of_bh (g : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ X : ℕ in atTop, c * X ≤ (g X : ℝ) * Real.log X ^ 60)
    (η : ℝ) (he : 0 < η) (hl : η < 1) : ∃ᶠ X : ℕ in atTop, (X : ℝ) ^ η ≤ g X := by
  have hs := (isLittleO_log_rpow_rpow_atTop ((60 : ℕ) : ℝ) (sub_pos.mpr hl)).def hc
  apply Eventually.frequently
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually hs,
    eventually_gt_atTop 1] with X hx hsmall hX
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans hX1
  have hlog := log_pos hX1
  change ‖log (X : ℝ) ^ ((60 : ℕ) : ℝ)‖ ≤ c * ‖(X : ℝ) ^ (1 - η)‖ at hsmall
  rw [rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hsmall
  apply le_of_mul_le_mul_right _ (pow_pos hlog 60)
  calc
    (X : ℝ) ^ η * log X ^ 60 ≤ (X : ℝ) ^ η * (c * (X : ℝ) ^ (1 - η)) :=
      mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans (one_le_rpow hX1.le he.le))
    _ = c * X := by rw [mul_left_comm, ← rpow_add hX0, add_sub_cancel, rpow_one]
    _ ≤ _ := hx

end Fibers
