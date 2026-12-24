# Erdős 142 — attempt notes (2026-12-24)

Page: https://erdosproblemaday.com/day/142-white-whale
Problem: https://www.erdosproblems.com/142  ($10,000)

**Outcome: not solved.** The asymptotic formula for $r_k(N)$ is still open.

## Statement

$r_k(N)$ = largest size of $A \subseteq \{1,\ldots,N\}$ with no non-trivial $k$-term AP.
Find $f_k$ with $r_k(N) / f_k(N) \to 1$ as $N\to\infty$.
FC: `FormalConjectures/ErdosProblems/142.lean`, `erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k`.

## State of the art (Dec 2026, from the day-page + links)

- Lower: $r_3(N) \ge N\,2^{-(C+o(1))\sqrt{\log_2 N}}$ with current certified $C \le 2.5856859$
  (Kawane v4, 13 Dec 2026, building on LaVerdi; conditional on the unrefereed
  Elsholtz–Roth framework).
- Upper: $r_3(N) \le N/(\log N)^{1+c}$ (Bloom–Sisask); Kelley–Meka
  $N\exp(-c(\log N)^{1/12})$; for all $k\ge3$, OpenAI Sept 2026 claims
  $r_k(N) \le C_k N\exp(-c_k(\log N)^{\varepsilon_k})$ (Lean proves a weaker bound).
- No asymptotic formula is known or proposed for any $k\ge3$. The scales are still
  separated: $N e^{-C\sqrt{\log N}}$ vs $N/(\log N)^{1+c}$.
- The FC statement is the value-slot form `r ~ answer`; lefttosolve records the
  #14031 "softmax enumerator" answer as a proof of a mis-stated version; the
  corrected "Behrend-shape Θ" statement (∃c>0, r_3 =Θ N e^{-c√log N}) has an open
  upper half.

## What I did / tried

1. Checked FC's formalisation (definition `Set.IsAPOfLengthFree.maxCard`, non-triviality via
   `ENat.card`).  It is faithful; the `answer` slot is the known gameable part (same
   `question value` convention as #4923).
2. Numerical probe from OEIS A003002 (r_3(n), n≤211), testing the natural
   "Behrend shape" $r_3(N)=N\exp(-(c+o(1))\sqrt{\log N})$:
   compute $c(N)=(\log(N/r_3(N)))^2/\log N$.
   - $c(20)=0.46$, $c(60)=0.57$, $c(100)=0.61$, $c(140)=0.65$, $c(211)=0.69$.
   - So the implied constant is still rising (and sits far below the
     $C\sqrt{\ln2}=2.153$ predicted by the current lower-bound record).
   - A log-log fit of $\log(N/r_3(N))$ against $\log\log N$ (n=20..211) gives
     exponent ≈ 1.16 (a pure $\log N$ scale), not 1/2.
   - $r_3(N)/(N/\log N)$: 1.25 at n=100 → 1.09 at n=211.
   Nothing here discriminates a candidate formula; it only says N=211 is not in the
   asymptotic regime.
3. Proved and formalised a boundary case (see PR #11729):
   for $k\ge3$ and $N<2k-1$,
   $r_k(N)=N$ if $N<k$, and $r_k(N)=N-1$ otherwise.
   Proof: then every k-AP has difference 1 (else $1+(k-1)d\ge2k-1$), so AP-free =
   no k consecutive integers; remove $k$; the full interval contains $\{1,\ldots,k\}$.
   Checked against OEIS (A003002, A003003) for k=3,4.
   This is the small "N bounded in terms of k" regime, not progress on the formula.

## Why no formula

Let $F(N)=\log(N/r_3(N))$.  Known bounds put $F$ between about $(\log N)^{1/12}$
(Kelley–Meka) and $C\sqrt{\log N}$ (Behrend).  A formula needs the exact shape of $F$,
its constant (which is still moving: the Behrend constant improved repeatedly in Dec
2026), and subleading terms.  Even the existence of a limit constant at the
$\sqrt{\log N}$ scale is not known; Fekete subadditivity does not apply at that scale
(the day-page's write-up).  No candidate formula exists in the literature.
