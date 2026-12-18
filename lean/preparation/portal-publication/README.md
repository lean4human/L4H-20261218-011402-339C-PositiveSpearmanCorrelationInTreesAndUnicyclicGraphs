# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Positive Spearman degree–betweenness correlation in trees and nonregular unicyclic graphs

## Original statement

    Let $G=(V,E)$ be a finite, simple, connected, unweighted graph with $n=|V|$. Assume that $G$ is a tree with $n\ge 3$, or that $n\ge 4$, $|E|=n$, and two vertices have different degrees. The latter conditions describe the nonregular unicyclic graphs in the question.
    
    Write $d(v)$ for vertex degree, $\sigma_{st}$ for the number of shortest $s$–$t$ paths, and $\sigma_{st}(v)$ for the number of those paths passing through $v$. Define the unnormalized geodesic betweenness by
    $$
    b(v)=\sum_{\substack{\{s,t\}\subseteq V\setminus\{v\}\\s\ne t}}\frac{\sigma_{st}(v)}{\sigma_{st}} .
    $$
    Each unordered endpoint pair occurs once, and connectedness gives $\sigma_{st}>0$.
    
    For either score $f=d$ or $f=b$, let
    $$
    R_f(v)=|\{w\in V:f(w)<f(v)\}|+\frac{|\{w\in V:f(w)=f(v)\}|+1}{2}.
    $$
    Thus each tied block receives the average of its one-based ascending ranks. The two midrank vectors have mean $\mu=(n+1)/2$. Set $S_{fg}=\sum_{v\in V}(R_f(v)-\mu)(R_g(v)-\mu)$ for $f,g\in\{d,b\}$. Show that $S_{dd}>0$ and $S_{bb}>0$, so the Pearson denominator $\sqrt{S_{dd}S_{bb}}$ is positive, and that
    $$
    \rho(G)=\frac{S_{db}}{\sqrt{S_{dd}S_{bb}}}>0.
    $$
    Together with Theorem 1.1 of the source, which gives $\tau_b(G)>0$ on these same graphs, this rules out a sign split at every eligible order.

## Source or original work

    Mostafa Mohamed Samy Mostafa, A Cyclomatic Phase Transition for Degree–Betweenness Rank Inversion in Connected Graphs, arXiv:2612.25511v1, Section 6, Open Problem 1, page 12. Section 2.1 and Definition 2.1 give the statistics on page 4. Theorem 1.1 gives Kendall positivity and the eligible orders on page 2.

## Definitions and assumptions

    The graph is finite, simple, connected, and unweighted. For trees the order satisfies $n\ge 3$. For nonregular unicyclic graphs the order satisfies $n\ge 4$, the graph has $n$ edges, and there are vertices $u,v$ with $d(u)\ne d(v)$. Degree and betweenness ties are allowed. Positivity of the Pearson denominator is part of the conclusion.
