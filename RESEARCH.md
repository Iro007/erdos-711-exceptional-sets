# Erdős problem 711 — working record

## Scope (27 December 2026)

For positive integers n and nonnegative m let f(n,m) be the minimum integer L
for which the open interval (m,m+L) contains distinct multiples a₁,…,aₙ of
1,…,n respectively. Periodicity extends the problem to m in ℤ. The two
questions are whether maxₘ f(n,m) ≤ n^(1+o(1)), and whether
maxₘ(f(n,m)−f(n,n)) tends to infinity. The second was answered by van Doorn.
Erdős offered 1,000 rupees for a proof of either in 1992. The target here is
the first assertion. A block of H consecutive integers corresponds to L=H+1.

Checked the [prize board](https://erdosproblemaday.com/board?prize=1),
[teorth database](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml),
[MathMining](https://mathmining.xyz/), [Bloom's entry](https://www.erdosproblems.com/711)
and [the submission list](https://erdosproblemaday.com/problem/711).
Excluded, among others, #710 and #671 with recent solution claims.
The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/711.lean)
uses natural numbers and strict endpoints.

## Sources checked

- Erdős and Pomerance (1980), *Matching the natural numbers up to n with
  distinct multiples in another interval*. Original upper exponent 3/2.
- [van Doorn](https://arxiv.org/abs/2601.16972) (2026), second assertion.
- [Chen and Korsky](https://arxiv.org/abs/2607.26450v2) (2026), §2 and
  appendix. Upper exponent 4/3, and super-polylogarithmic loss over n in
  the lower bound.
- [Shin](https://github.com/La5u/erdos-711) (December 2026), Theorems 1–3.
  Upper bound O(n^(4/3)/(log(2n))^(1/3)), prime reduction and moderate shifts.
- [Prime reduction in Lean](https://itsdavis.com/solved-conjectures/results/erdos-711-distinct-multiples/).
- [Beltran](https://erdosproblemaday.com/submission/nk2wbu), M(27)=64 and
  M(28)=67. [Ameztoy](https://erdosproblemaday.com/submission/7z48yu),
  explicit obstruction families. These use finite n.

## Attempts

By Hall, a failure produces s distinct steps ≤ n and a union U of fewer
than s points containing one long arithmetic progression per step.
Counting pairs costs a divisor bound and stalls at length s^(1/2+o(1)).
Counting length-three paths and projecting modulo the first step gives
the Chen–Korsky s^(1/3+o(1)) scale. Applying a fixed-slope projection
bound separately in short blocks only gives exponent 2−1/1.67513… for
the total length. The main obstruction is that typical residue fibres
can be singletons, so improving the exponent on large fibres alone loses
all gain. The paired projections in [Montero Canete's work](https://github.com/mocca95/erdos-711-distinct-multiples)
would require beating 3/2 in a restricted projection problem in the
fixed-time regime. [Zamir's popular point method](https://hexagonmath.org/2612.03054)
uses many more directions than are available here. With s directions
of length L covering s points, the direct energy comparison gives only
sL² ≲ s²/√L. I did not find a contradiction from these constraints.

The idea of selecting an n-rough quotient on every row is already used
by [Davis for the period mean](https://itsdavis.com/solved-conjectures/results/erdos-pomerance-mean-matching/).
For a prescribed row and an adversarial start the Chinese remainder
theorem can arrange a different prime hit at every position.

## Partial theorem and review

Theorem 1 in [the manuscript](paper.pdf) uses the depth $t+1$ and
$L=\lceil n^\lambda\rceil$. For every integer $t\ge1$ with
$1/(t+2)<\lambda\le1$, the fraction of starts that fail in a block of
$T\ge\exp(n^c)$ consecutive starts is at most $\exp(-C n^c)$ for some
$C>0$, for every fixed $0<c<\lambda+\lambda/t$ and sufficiently large $n$.
The threshold for $n$ is independent of the location of the block. For
initial blocks $[0,T)$ the bound holds for every $T\ge1$ if $0<c<\lambda/t$.
The main range of interest is $\lambda<1/3$, since Shin's uniform upper
bound already implies zero exceptions for $\lambda\ge1/3$.

Shin's Theorem 2(c) gives fixed-power savings on initial intervals. His
quotient tests and direct incidence count motivate the row argument here.
The work on [mean matching](https://itsdavis.com/solved-conjectures/results/erdos-pomerance-mean-matching/proof/)
by OpenAI Codex in Cinna Davis's project gives fixed-power tail bounds
over full periods at a shorter window length. [Montero Canete](https://github.com/mocca95/erdos-711-distinct-multiples)
treats moderate starts. The contribution proposed here is the
stretched-exponential rate on arbitrary translated blocks, derived by
a reciprocal estimate for truncated divisors and a growing moment of
the union of prime factors across a row. The literature search found
no prior statement covering this whole estimate. Priority remains open
to external review.

An independent AI referee checked the mathematical argument before
publication. The review settled the following points.

- The final candidate can equal $m+nL$. The open endpoint must be
  $m+nL+1$. The estimates with $L/2$ are real inequalities and also
  work for odd $L$.
- At each step one peels the least divisor above the cutoff from the
  current remainder. This allows repeated factors.
- Even if a chosen prime divides $d$, fixing the remainder modulo $d$
  makes compatible starts differ by a multiple of $dP$, where $P$ is
  the product of the selected primes. Coprimality of $d$ and $P$ is
  unnecessary.
- The lower endpoint $\lambda=1/(t+2)$ fails the finite capacity
  condition in this argument. At $c=\lambda+\lambda/t$ there is
  no room to choose $c-\lambda<b<\lambda/t$. Both inequalities in the
  theorem are strict.

The Lean proofs of `finite_tail`, `translated_tail` and `initial_tail` compile
with only `propext`, `Classical.choice` and `Quot.sound`. Each proof module
also passed kernel replay in a separate `leanchecker` process. See the
[build instructions](README.md#proof-and-reproducibility).

## Obstruction and next step

Write $Q=\operatorname{lcm}(1,\dots,n)$. In the interesting range,
$\log Q\sim n$ and $c<1$. The upper bound $Q\exp(-C n^c)$ over one
period therefore still allows individual bad starts. At $m=Q-1$ row 1
hits every prime in $(L,n]$ at a single quotient. In the example
$\lambda=7/25$ and $B=n^{13/100}$, the prime number theorem gives
$\pi(n)-\pi(L)\sim n/\log n>LB/4$ for large $n$. Yet the assignment
$a_d=Q+d$ succeeds whenever $L\ge2$. This shows that even for
admissible parameters the row condition alone cannot imply failure.

In a minimal Hall-deficient family every covered point occurs in at least
two rows. Deleting a row with a private point would preserve the deficiency.
I tested the stronger requirement of simultaneous cancellations at each
position. For $v\in\{0,1\}^3$, take the primes and first offsets

$$p_v=17341+210(v_0+3v_1+9v_2),\qquad b_v=1+210(21-3v_1-9\cdot2v_2).$$

For $m=407375463681385085172092976151051$, the multiples of $p_v$ in
$(m,m+40144)$ have offsets $b_v+jp_v$, $j=0,1,2$. Flipping bit $j$
preserves this offset and switches parity. The projections of the even
and odd groups thus agree as multisets at each of the three times.
Each point lies on exactly two rows. Yet selecting position 0 on even
rows and 1 on odd rows gives an injection. The example tests just these
eight rows. It gives no asymptotic counterexample.

The [generic projection bounds](https://arxiv.org/abs/2611.06470) require
generic directions. For integer times $0,\ldots,L-1$, even the linear
system of all line sums has a kernel on a polynomial-size grid. Take
$0\le p<2L$ and $0\le b<2L^2$ with integer coordinates.
There are $4L^3$ unknowns and
at most $\sum_{j=0}^{L-1}(2L^2+j(2L-1))<4L^3$ sums along $b+jp$.
Such a kernel need not have distinct prime slopes. Generic injectivity
cannot simply be assumed on the required integer directions.

The next step for #711 would be to exploit the distinct slopes *and*
the full deficiency $|U|<s$ in a bound beyond the $s\gg L^3$ threshold
of [the simultaneous projection test](https://github.com/1337isnot1337/solved-conjectures/issues/1367).
In the estimate from Shin's lemma, the diagonal term $s|U|$ alone in
the second moment allows $s\gg L^3$ when $|U|$ is comparable to $s$.
Discarding high multiplicities does not remove this diagonal.

## Reproducible computation

Run `python3 experiments/check.py` with Python 3.10 or newer. Over each
whole period for 2 ≤ n ≤ 12 the observed maximum of f is 2n−1.
The script checks distinct representatives, a failing subfamily one unit
below each threshold, the divisor estimate for q ≤ 1500 at six row
lengths, and simultaneous prime hits with d ≤ 13. These are finite tests.

Run `lake env lean experiments/PrimeRows.lean` for the simultaneous
projection example above. Its four declarations check primality, row
endpoints and divisibility, double coverage with opposite parities, and
the explicit assignment.
