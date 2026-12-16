# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Generating function for directed animals in a half plane

## Original statement

    Is $a(n)$ the term of index $n+1$ of A259757 for every $n\ge0$? Equivalently, do the identities $A=1+2xA+4x^2A^2+3x^3A^3+x^4A^4$ and $P^2=1+x+xP^5$ hold?

## Source or original work

    Jeff Sponaugle stated this conjecture in December 2026 in Alain Denise’s OEIS entry A011791. Paul D. Hanna recorded the comparison series in A259757.

## Definitions and assumptions

    A directed animal is a finite set containing $(0,0)$. Every site has a path from the origin within the set using steps $(k,1)$ with $k\in\{0,1,2,3\}$. For $n\ge0$, let $a(n)$ count such sets of size $n+1$ with $2i\le3j$ at every site $(i,j)$. Work over $\mathbb{Z}[[x]]$ with $A=\sum_{n\ge0}a(n)x^n$ and $P=1+xA$. The series of A259757 has constant term one and satisfies the displayed equation for $P$.
