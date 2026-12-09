# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Anzis et al. Conjecture 10.1 on Schur vanishing for 2-staircases with at least two parts

## Original statement

    Let $F$ be any finite field of cardinality $q$ and let $n\ge 2$ be an integer. For the 2-staircase partition $\lambda=(2n,2n-2,\ldots,4,2)$, prove that under a uniformly random specialization of the complete homogeneous generators to $F$,
    
    $$
    \Pr(s_\lambda\mapsto 0)=\frac{q^2+q-1}{q^3}.
    $$
    
    Equivalently, prove the following count for the determinant and sample defined below.
    
    $$
    \#\{a\in F^{3n-1}\mid J_n(a)=0\}=q^{3n-4}(q^2+q-1).
    $$

## Source or original work

    Ben Anzis, Shuli Chen, Yibo Gao, Jesse Kim, Zhaoqi Li, and Rebecca Patrias, Jacobi–Trudi Determinants over Finite Fields, arXiv:1611.00216v1 (1 November 2016), DOI 10.48550/arXiv.1611.00216. §10.2, Conjecture 10.1, printed and PDF p. 38. The target covers the displayed 2-staircases with at least two parts. The specialization is defined in §2, Theorem 2.2 and the paragraph after it (p. 4).

## Definitions and assumptions

    Write $a_k$ for the image of the complete homogeneous symmetric function $h_k$. Choose $a=(a_1,\ldots,a_{3n-1})$ uniformly in $F^{3n-1}$, with $a_0=1$ and $a_k=0$ for $k<0$. All occurrences of a given index use the same sampled value. The largest index in the Jacobi–Trudi determinant is $3n-1$, so this tuple determines the specialized Schur function
    
    $$
    J_n(a)=\det\bigl(a_{2n+2-3i+j}\bigr)_{1\le i,j\le n}.
    $$
    
    The displayed shape has terminal parts $4,2$. The one-part shape $(2)$, obtained by extending the pattern to $n=1$, instead has vanishing probability $1/q$.
