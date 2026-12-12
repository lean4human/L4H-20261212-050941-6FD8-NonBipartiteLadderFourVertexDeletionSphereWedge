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

## Source attribution

Authors: Anshu Agarwal, Biplab Basak, Utkarsh Dubey, Debolina Ghosh

Location: Question Nine dot Two, first sentence, on four-vertex deletion in non-bipartite ladders.

Agarwal, Basak, Dubey, and Ghosh posed the question. Their main theorem establishes the wedge formula for smaller cut indices, and Table Two reports reduced Betti numbers for two non-bipartite ladders at the cut index in this question.

Previous manuscript commit: `716e1e634444cf061323aea41ac2ceb16d6dfbc5`

## 中文题面

对规定范围内的每一个梯图 $G$，割复形 $\Delta_{2n-4}(G)$ 的几何实现是否同伦等价于恰好 $\beta_{2n-4}(G)$ 个三维球面 $S^3$ 的楔和？

$\Delta_k(G)$ 的极大面是 $k$ 元顶点集 $S$ 的补集 $V(G)\setminus S$，其中诱导子图 $G[S]$ 不连通。这里 $k=2n-4$，因此极大面正是删去后使 $G$ 不连通的四元顶点集。

问题中的球面个数由原文公式给出
$$
\beta_k(G)=\binom{2n-1}{k-1}-c_k(G)+b_{k+1}(G).
$$
其中 $c_k(G)$ 计数诱导连通子图的 $k$ 元顶点集，$b_{k+1}(G)$ 计数诱导二连通子图的 $(k+1)$ 元顶点集。二连通子图至少有三个顶点，本身连通，且删去其中任一顶点后仍连通。
