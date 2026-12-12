# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wedges of three-spheres for four-vertex deletion cut complexes of non-bipartite ladders

## Original statement

    For every ladder $G$ in the specified range, is the geometric realization of $\Delta_{2n-4}(G)$ homotopy equivalent to a wedge of exactly $\beta_{2n-4}(G)$ copies of the three-sphere $S^3$?
    
    The facets of $\Delta_k(G)$ are the complements $V(G)\setminus S$ of the $k$-vertex sets $S$ for which the induced subgraph $G[S]$ is disconnected. Here $k=2n-4$, so the facets are the four-vertex sets whose deletion disconnects $G$.
    
    The number of spheres in the question is specified by the paper's formula
    $$
    \beta_k(G)=\binom{2n-1}{k-1}-c_k(G)+b_{k+1}(G).
    $$
    Here $c_k(G)$ counts the $k$-vertex sets inducing connected subgraphs, and $b_{k+1}(G)$ counts the $(k+1)$-vertex sets inducing two-connected subgraphs. An induced subgraph is two-connected if it has at least three vertices, is connected, and stays connected after deleting any one of its vertices.

## Source or original work

    Anshu Agarwal, Biplab Basak, Utkarsh Dubey, and Debolina Ghosh, 2026 preprint on the cut complexes of circular and Möbius ladders, first version, Question Nine dot Two, first sentence.

## Definitions and assumptions

    Let $n\ge 5$ be an integer, let $t\in\{0,1\}$ with $n+t$ odd, and put $G=G_n^t$. Its vertices are $(i,\varepsilon)$ with $0\le i<n$ and $\varepsilon\in\{0,1\}$. The edges are the rungs $\{(i,0),(i,1)\}$, the rails $\{(i,\varepsilon),(i+1,\varepsilon)\}$ for $0\le i\le n-2$, and the seam edges $\{(n-1,\varepsilon),(0,(\varepsilon+t)\bmod 2)\}$.
    
    This includes the circular ladders $CL_n=G_n^0$ for odd $n$ and the Möbius ladders $M_{2n}=G_n^1$ for even $n$. These are precisely the non-bipartite ladders in the two families.
