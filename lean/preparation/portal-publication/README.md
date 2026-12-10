# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229692 recurrence for six-column two-defect three-colour arrays

## Original statement

    Prove the empirical OEIS A229692 recurrence for the count $a(n)$ of row-major normalized three-colour arrays with $n$ rows, six columns and exactly two defects. For every integer $n\ge 12$, the following equality holds in $\mathbb{Z}$:
    
    $$
    \begin{aligned}
    a(n)={}&75a(n-1)-2145a(n-2)+29368a(n-3)\\
    &-205200a(n-4)+803115a(n-5)-1842183a(n-6)\\
    &+2460375a(n-7)-1771470a(n-8)+531441a(n-9).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229692 (entry credited 27 September 2013), bibkey hardin2013a229692. A229692, NAME, OFFSET (1,1), FORMULA (the empirical recurrence for n > 11), and AUTHOR (27 September 2013).

## Definitions and assumptions

    For every positive integer $n$, consider arrays $f:\{0,\ldots,n-1\}\times\{0,\ldots,5\}\to\{0,1,2\}$. The bonds are the horizontal pairs $(i,j),(i,j+1)$ for $0\le i<n$ and $0\le j<5$, and the antidiagonal pairs $(i,j+1),(i+1,j)$ for $0\le i<n-1$ and $0\le j<5$. Each bond with equal endpoint colours counts as one defect. Count only arrays with exactly two defects. In row-major order, of rank $6i+j$, every occurrence of a colour $c$ must have an earlier occurrence of every colour $b<c$. A colour may be absent. Let $a(n)$ be the number of these arrays.
