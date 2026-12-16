# Generating function for directed animals in a half plane

## Original statement

Is $a(n)$ the term of index $n+1$ of A259757 for every $n\ge0$? Equivalently, do the identities $A=1+2xA+4x^2A^2+3x^3A^3+x^4A^4$ and $P^2=1+x+xP^5$ hold?

## Source or original work

Jeff Sponaugle stated this conjecture in December 2026 in Alain Denise’s OEIS entry A011791. Paul D. Hanna recorded the comparison series in A259757.

## Definitions and assumptions

A directed animal is a finite set containing $(0,0)$. Every site has a path from the origin within the set using steps $(k,1)$ with $k\in\{0,1,2,3\}$. For $n\ge0$, let $a(n)$ count such sets of size $n+1$ with $2i\le3j$ at every site $(i,j)$. Work over $\mathbb{Z}[[x]]$ with $A=\sum_{n\ge0}a(n)x^n$ and $P=1+xA$. The series of A259757 has constant term one and satisfies the displayed equation for $P$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Directed animals in a half plane on the lattice with four outgoing steps

https://raw.githubusercontent.com/oeis/oeisdata/4061f521d552fb414d05d1b7d3d77ef55902cbfb/seq/A011/A011791.seq

File SHA-256: 2da61a60b1fbd71958aa9ca2b39bcfa33a28b09121efd4a703b32395740c97ab

Generating function conjecture, line 9

Conjecture: a(n) = A259757(n+1); equivalently, the g.f. A(x) satisfies A(x) = 1 + 2*x*A(x) + 4*x^2*A(x)^2 + 3*x^3*A(x)^3 + x^4*A(x)^4, or P(x) = 1 + x*A(x) satisfies P(x)^2 = 1 + x + x*P(x)^5.
