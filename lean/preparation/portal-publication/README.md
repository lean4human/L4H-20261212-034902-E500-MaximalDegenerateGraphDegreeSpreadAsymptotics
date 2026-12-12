# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Caro, Škrekovski and Zarb’s Problem 53 on degree-spread asymptotics in maximal degenerate graphs

## Original statement

    For each fixed positive integer $d$ and nonnegative integer $k$, determine the leading term of the minimum degree-spread number
    $$
    \mathrm{MD}(n,d,k)=\min\{\mathrm{sp}(G,k):G\text{ is a maximal }d\text{-degenerate graph on }n\text{ vertices}\}.
    $$
    Prove the closed form for the leading coefficient established by Caro and Zarb.
    
    $$
    \lim_{n\to\infty}\frac{\mathrm{MD}(n,d,k)}{n}
    =\frac{2(th-d)}{ht(t+1)},
    \qquad h=k+1,\quad
    t=\max\left\{1,\left\lceil\frac{2d}{h}\right\rceil\right\}.
    $$

## Source or original work

    Yair Caro, Riste Škrekovski and Christina Zarb, Spreads of degrees in maximal planar graphs – an exposition, first arXiv version, 2026, Section Five, Problem 53.

## Definitions and assumptions

    All graphs are finite, simple and undirected. A graph is $d$-degenerate if every nonempty subgraph has a vertex of degree at most $d$ within that subgraph. Such a graph is maximal $d$-degenerate if adding any missing edge on the same vertex set destroys $d$-degeneracy.
    
    For $G=(V,E)$, the number $\mathrm{sp}(G,k)$ is the largest size of a nonempty set of vertices whose degrees in $G$ differ pairwise by at most $k$. Equivalently, it is the most vertices with degrees in a single window $[a,a+k]$ for a nonnegative integer $a$. The order $n$ tends to infinity through the integers with $n\ge d+1$.
