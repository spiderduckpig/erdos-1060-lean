# A conditional disproof of the bounds in Erdős problem 1060

**Lean verifies the implication. The simultaneous prime-value conjecture remains open.**

Let $\sigma(k)$ denote the sum of the positive divisors of $k$, and write

$$
H(k)=k\sigma(k),\qquad f(n)=\lvert\lbrace k\ge 1\mid H(k)=n\rbrace\rvert.
$$

[Erdős problem 1060](https://www.erdosproblems.com/1060) asks whether $f(n)$
grows at most as $n^{o(1/\log\log n)}$, and whether even a fixed power of
$\log n$ suffices. Under the Bateman–Horn prediction for a single explicit
family, **both answers are negative**. The quantitative conclusion is

$$
\limsup_{n\to\infty,\ f(n)>0}
\frac{\log f(n)\log\log n}{\log n}\ge\frac{\log 2}{248}.
$$

[Theorem statement](Challenge.lean) · [Lean proof](Solution.lean) · [Mathematical argument and numerical certificate](https://github.com/spiderduckpig/erdos-1060-conditional/tree/8829d4a16aa9fd48f28613baf6e3573de33366e1)

## What Lean proves

The theorem `Erdos1060.conditional_disproof` first establishes the existence
of 60 distinct polynomials with natural coefficients, each of positive degree
and irreducible over the rationals. For every prime there is an integer
argument where the product is nonzero modulo that prime. These conclusions
require no hypothesis on the distribution of primes.

Let $g(X)$ count the positive integers $s\le X$ at which **all 60 values**
are prime. The same tuple has three properties.

1. If $g(X)(\log X)^{60}\ge cX$ for some fixed $c>0$ and all sufficiently
   large $X$, the displayed bound holds and both proposed upper bounds fail.
   This is the lower bound supplied by the [Bateman–Horn conjecture](https://arxiv.org/abs/1807.08899)
   for this tuple. The formal hypothesis states the inequality directly.
2. For any $\eta>0$, if $g(X)\ge X^\eta$ for arbitrarily large $X$, the
   lower bound becomes $\eta\log 2/248$. This still excludes both upper bounds.
3. Infinitely many successful parameters alone imply that $f$ is unbounded.

The theorem expresses a lower bound on the limsup by exceeding every smaller
positive constant at arbitrarily large targets with $f(n)>1$. All logarithms
are natural. The normalized quantity is used only at $n\ge 3$.

## Why a constant ratio suffices

A successful parameter gives two different integers $U_s,V_s$. Their images
satisfy $H(U_s)/H(V_s)=R$ with the same positive rational $R$ at every
parameter. For instance, with disjoint prime supports at $s$ and $t$,

$$
H(U_s V_t)=H(V_s U_t).
$$

For $m$ parameters with pairwise disjoint supports, choose $U$ at exactly
$\lfloor m/2\rfloor$ of them and $V$ at the rest. All products have the
same image, since the same power of $R$ occurs each time. Their prime
exponents distinguish all $\binom{m}{\lfloor m/2\rfloor}$ choices.
Each input has weighted degree 124, so the image of a single choice is
at most a fixed constant times $X^{248}$. This explains the denominator
in the result.

## Where to check the proof

| File | Role |
| --- | --- |
| [Data](Fibers/Data.lean) | The coefficient lists, exponents, offset, step and ratio. The variable in the text is $w=x+256$. Dividing each numerator and denominator by the same content makes the numerator primitive. |
| [Irred](Fibers/Irred.lean) | Finite-field reductions, Frobenius powers and Bézout identities exclude all possible small factors. Gauss's lemma transfers this to the rationals. |
| [Local](Fibers/Local.lean) and [Transport](Fibers/Transport.lean) | The common progression gives integral polynomials. Unit values handle primes dividing the step. For the other primes the product has degree at most 184, smaller than the prime. An invertible affine change preserves irreducibility. |
| [Identity](Fibers/Identity.lean) | After clearing denominators, both polynomial sides have nonnegative coefficients whose sums are below $2^{5500}$. Lean checks equality at that radix and proves the coefficients agree by uniqueness of the digits. |
| [Arithmetic](Fibers/Arithmetic.lean), [Selection](Fibers/Selection.lean) and [Counting](Fibers/Counting.lean) | Multiplicativity, removal of overlapping prime supports, and the equal-image argument. |
| [Size](Fibers/Size.lean), [Growth](Fibers/Growth.lean), [Multiplicity](Fibers/Multiplicity.lean) and [Unbounded](Fibers/Unbounded.lean) | The degree cost, logarithmic estimates, and all three consequences. |
| [Targets](Fibers/Targets.lean) | The negated bounds use the exact propositions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/ErdosProblems/1060.lean). The reference counts zero among candidate inputs. Lean proves the counts agree for positive targets. |

The [written proof](https://github.com/spiderduckpig/erdos-1060-conditional/blob/8829d4a16aa9fd48f28613baf6e3573de33366e1/README.md)
also discusses primitive pairs. That separate observation lies outside the
compared theorem. The Lean development checks the numerical data internally.
It needs neither the external certificate program nor a primality experiment.

## Reproduction

Lean and Mathlib are pinned by [lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json). With Elan installed, run

```sh
lake exe cache get
lake build Challenge Solution
lake env leanchecker --fresh -v Solution
```

The two modules state the same theorem and must be imported separately.
The single placeholder in `Challenge.lean` supplies the statement for
Comparator. `Solution.lean` imports the proof and has no dependency on
`Challenge.lean`. The transitive axiom check for the theorem reports
only `propext`, `Classical.choice` and `Quot.sound`. The prime-counting
conditions occur as hypotheses in the statement.

## Context and attribution

The mathematical source is the [companion writeup](https://github.com/spiderduckpig/erdos-1060-conditional/tree/8829d4a16aa9fd48f28613baf6e3573de33366e1).
An [earlier Bateman–Horn argument in the cubres archive](https://github.com/cubres/erdos-1060-research/blob/c039361f47e67e10a4672e7259e03868ed093cce/research/erdos1060_audit_20260907/inputs/erdos1060_handoff/source/chapters/bh.tex)
estimates the cost of recording cycles in a particular graph. The present
construction cancels the remaining factors to give a lower bound on actual
preimage counts. Mąkowski's Mersenne-prime construction, described in
[Kominers, Remark 4.2](https://scottkom.com/assets/articles/Kominers_ksigmak.pdf),
would yield unbounded multiplicity assuming infinitely many Mersenne primes.

The definitions and proof are included in this repository. The two target
statements are adapted from the Formal Conjectures project. See [NOTICE](NOTICE)
and [formalization.yaml](formalization.yaml) for attribution and review details.
Licensed under [Apache-2.0](LICENSE).
