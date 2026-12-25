/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted here by isolating the two propositions and proving reductions
from each to a bound on the count over positive inputs.
-/
module

public import Fibers.Multiplicity
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Comparison with the Formal Conjectures statements for problem 1060

The reference counts natural numbers up to n, including zero. For each
positive target this is the same count as the one over positive inputs.
Both implications below allow arbitrary signed real exponents.
-/

namespace Fibers
open Asymptotics Filter Finset Real
open scoped ArithmeticFunction.sigma

def PartI : Prop :=
  ∃ h : ℕ → ℝ,
    h =o[atTop] (fun n ↦ 1 / log (log n)) ∧
    ∀ᶠ n in atTop, #{k ≤ n | k * σ 1 k = n} ≤ (n : ℝ) ^ h n

def PartII : Prop :=
  ∃ C : ℝ, (fun n ↦ (#{k ≤ n | k * σ 1 k = n} : ℝ)) =O[atTop] (fun n ↦ log n ^ C)

theorem count_eq {n : ℕ} (hn : 0 < n) : #{k ≤ n | k * σ 1 k = n} = f n := by
  unfold f
  apply congrArg (fun S : Finset ℕ => S.card)
  apply Finset.ext
  intro k
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
  unfold H
  exact ⟨fun ⟨hkn, he⟩ => ⟨⟨Nat.pos_of_ne_zero (fun h => by
    subst k
    rw [zero_mul] at he
    exact hn.ne he), hkn⟩, he⟩, fun ⟨⟨_, hkn⟩, he⟩ => ⟨hkn, he⟩⟩

private theorem large_log : ∀ᶠ n : ℕ in atTop, 1 < log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1

theorem partI_upper (h : PartI) : UpperOne := by
  obtain ⟨u, hu, hb⟩ := h
  intro ε hε
  filter_upwards [hu.def hε, hb, large_log, eventually_gt_atTop 0] with n hs hn hl hp
  rw [count_eq hp] at hn
  have hr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hp)
  have he : 0 ≤ 1 / log (log n) := (one_div_pos.mpr (log_pos hl)).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg he, ← mul_div_assoc, mul_one] at hs
  exact hn.trans (rpow_le_rpow_of_exponent_le hr ((le_abs_self _).trans hs))

theorem partII_upper (h : PartII) : UpperTwo := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨A, hA, hb⟩ := hC.exists_pos
  refine ⟨A, max 1 C, hA, lt_max_of_lt_left zero_lt_one, ?_⟩
  filter_upwards [hb.bound, large_log, eventually_gt_atTop 0] with n hn hl hp
  rw [count_eq hp, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hl.le) C)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hl.le (le_max_right _ _)) hA.le)

theorem exclude_reference (h : ¬ UpperOne ∧ ¬ UpperTwo) : ¬ PartI ∧ ¬ PartII :=
  ⟨mt partI_upper h.1, mt partII_upper h.2⟩

theorem positive_growth {c : ℝ} (hc : Growth c) :
    ∀ d : ℝ, 0 < d → d < c → ∀ N : ℕ, ∃ n : ℕ,
      N ≤ n ∧ 3 ≤ n ∧ 1 < f n ∧ d * log n < log (f n) * log (log n) := by
  intro d hd hdc N
  obtain ⟨n, hn, hn3, h⟩ := hc d hdc N
  refine ⟨n, hn, hn3, ?_, h⟩
  have hl : 0 < d * log n :=
    mul_pos hd (log_pos (by exact_mod_cast (show 1 < n by omega)))
  have ht := lt_trans hl h
  by_contra! hf
  have hv : f n = 0 ∨ f n = 1 := by omega
  rcases hv with hv | hv <;> simp [hv] at ht

end Fibers
