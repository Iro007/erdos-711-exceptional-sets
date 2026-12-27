# Exceptional starting points for distinct multiples in translated intervals

**Ignacio Rosales · Partial result on [Erdős problem 711(i)](https://www.erdosproblems.com/711)**

The [paper](paper.pdf) proves two exceptional-set estimates. Lean 4 verifies both estimates and the underlying finite inequality. The maximum over all starting points remains open.

## Main result

Let $f(n,m)$ be the least integer $h$ for which the open interval $(m,m+h)$ contains distinct integers $a_d$ with $d\mid a_d$ for $1\le d\le n$. Fix an integer $t\ge 1$ and a real $1/(t+2)<\lambda\le1$. Set $L=\lceil n^\lambda\rceil$.

For each $0<c<\lambda+\lambda/t$ there exists $C>0$ such that for all sufficiently large $n$, all nonnegative integers $M$ and all integers $T\ge\exp(n^c)$,

$$
\#\{m\in\mathbb Z\mid M\le m<M+T,\ f(n,m)>nL+1\}
\le T\exp(-C n^c).
$$

For $M=0$ the bound holds for every integer $T\ge1$ when $0<c<\lambda/t$.

For example, $t=2$, $\lambda=7/25$ and $c=2/5$ allow $C=13/1600$ in the translated bound. Each failed matching forces one row of consecutive quotients to meet many distinct primes. Counting ordered choices of these primes and using the spacing between compatible starts gives the bound.

## Proof and reproducibility

The project uses Lean and Mathlib v4.36.0. From the project root with [Elan](https://github.com/leanprover/elan) installed, run

~~~sh
lake exe cache get
lake build
~~~

The [root module](Erdos711.lean) prints the axioms of all three theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The matching predicate follows the natural-number formulation of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/711.lean) by The Formal Conjectures Authors (Apache-2.0). The Lean variable `u` stands for $\lambda$.

| Result | Lean declaration |
| --- | --- |
| Counting truncated divisors | [`Erdos711.truncated_bound`](Erdos711/Divisors.lean) |
| Necessary condition for failure | [`Erdos711.row_certificate`](Erdos711/Rows.lean) |
| Theorem 2, finite inequality | [`Erdos711.finite_tail`](Erdos711/Counting.lean) |
| Divisor growth and admissible parameters | [`uniform_divisor_bound`](Erdos711/Growth.lean), [`admissible_eventually`](Erdos711/Parameters.lean) |
| Theorem 1(i), translated blocks | [`Erdos711.translated_tail`](Erdos711/Tail.lean) |
| Theorem 1(ii), all initial blocks | [`Erdos711.initial_tail`](Erdos711/Initial.lean) |

To replay the seven proof modules through the Lean kernel, start one checker process per module. This avoids a crash observed with a single invocation over the entire package.

~~~sh
lake env python3 - <<'PY'
from pathlib import Path
from subprocess import check_call
for module in sorted(Path('Erdos711').glob('*.lean')):
    check_call(['leanchecker', '-v', 'Erdos711.' + module.stem])
PY
~~~

Run `lake env lean experiments/Example.lean` to check the [example](experiments/Example.lean) with all quantifiers, interval endpoints and divisibility conditions written out. Run `python3 experiments/check.py` with Python 3.10 or newer for the finite checks. Compile [the manuscript](paper.tex) with `pdflatex paper.tex` twice to resolve cross-references.

[Research notes](RESEARCH.md) cover the literature, finite evidence, independent adversarial review and the obstruction to proving a worst-case bound. Devin (Cognition) carried out the research and formalization under Ignacio Rosales's direction. A separate Devin session reviewed the mathematics.
