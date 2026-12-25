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

The two propositions in the definition of 'fails' are included here with
negations, as consequences under an explicit prime-counting assumption.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Fibers.Targets
public import Fibers.Unbounded
public import Fibers.Local
public import Fibers.Irred

@[expose] public section

/-!
# A conditional disproof of both bounds in Erdős problem 1060

Write f(n) for the number of positive integers k with k times its divisor
sum equal to n. The two negated statements in `fails` are those of the
Formal Conjectures project. Their count includes 0, which has no effect
for positive n.

The existence and admissibility of the family P are unconditional.
All coefficients are natural numbers. The degree and irreducibility tests
are explicit, and no prime divides the product at every argument.

The first implication uses only the lower bound predicted by Bateman–Horn
for this one family. Its simultaneous prime values are counted on 1 through X.
The conclusion `reaches L` states that along positive multiplicities the
limsup of log f(n) times log log n divided by log n is at least L.
The second implication uses an arbitrary positive power along a subsequence.
The last implication needs only infinitely many simultaneous prime values.
None of the three assumptions about the supply of primes is proved here.
-/

open Asymptotics Filter Finset Polynomial Real
open scoped ArithmeticFunction.sigma

theorem Erdos1060.conditional_disproof :
    let f : ℕ → ℕ := fun n => #{k ∈ Icc 1 n | k * σ 1 k = n}
    let reaches : ℝ → Prop := fun L =>
      ∀ d : ℝ, 0 < d → d < L → ∀ N : ℕ, ∃ n : ℕ,
        N ≤ n ∧ 3 ≤ n ∧ 1 < f n ∧ d * log n < log (f n) * log (log n)
    let fails : Prop :=
      (¬ ∃ h : ℕ → ℝ,
        h =o[atTop] (fun n ↦ 1 / log (log n)) ∧
        ∀ᶠ n in atTop, #{k ≤ n | k * σ 1 k = n} ≤ (n : ℝ) ^ h n) ∧
      (¬ ∃ C : ℝ, (fun n ↦ (#{k ≤ n | k * σ 1 k = n} : ℝ)) =O[atTop]
        (fun n ↦ log n ^ C))
    ∃ P : Fin 60 → ℕ[X],
      Function.Injective P ∧
      (∀ i, 0 < (P i).natDegree ∧ Irreducible ((P i).map (Nat.castRingHom ℚ))) ∧
      (∀ p : ℕ, p.Prime → ∃ s : ℕ, ∀ i, ¬ p ∣ (P i).eval s) ∧
      let primeAt : ℕ → Prop := fun s => ∀ i, ((P i).eval s).Prime
      let g : ℕ → ℕ := fun X => #{s ∈ Icc 1 X | ∀ i, ((P i).eval s).Prime}
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ (g X : ℝ) * log X ^ 60) →
        reaches (log 2 / 248) ∧ fails) ∧
      (∀ η : ℝ, 0 < η → (∃ᶠ X : ℕ in atTop, (X : ℝ) ^ η ≤ g X) →
        reaches (η * log 2 / 248) ∧ fails) ∧
      ((∃ᶠ s : ℕ in atTop, primeAt s) → ∀ K : ℕ, ∃ n : ℕ, 1 ≤ n ∧ K ≤ f n) := by
  obtain ⟨P, hr, ha⟩ := Fibers.local_witness
  have hi (i : Fibers.Idx) := Fibers.transfer_irreducible hr i (Fibers.row_irreducible i)
  have hd (i : Fibers.Idx) := Fibers.positive_degree (P i) (hi i)
  refine ⟨P, Fibers.distinct hr, fun i => ⟨hd i, hi i⟩, ha, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨hg, hf⟩ := Fibers.bh_result hr hd h
    exact ⟨Fibers.positive_growth hg, Fibers.exclude_reference hf⟩
  · intro η he h
    obtain ⟨hg, hf⟩ := Fibers.power_result hr hd η he h
    exact ⟨Fibers.positive_growth hg, Fibers.exclude_reference hf⟩
  · intro h
    exact Fibers.unbounded hr hd h
