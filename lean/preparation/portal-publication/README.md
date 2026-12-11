# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Guoqing Wang’s conjecture on the algebraic Davenport constant of finite semigroups

## Original statement

    Let $S$ be a finite commutative semigroup and $K$ a field. Suppose that $K$ is a splitting field of $S$, or that $\operatorname{char}K=p$ for some prime $p$ and $\exp(S)$ is a power of $p$. Does the following equality always hold?
    
    $$
    d(S,K)=\max_{a\in S}\left\{\varepsilon_a D_{\bar a}(S/\mathcal H)+d\bigl(\Gamma(H_a),K\bigr)\right\},
    \qquad
    \varepsilon_a=
    \begin{cases}
    0 & \text{if }\langle a\rangle\text{ is a group},\\
    1 & \text{otherwise}.
    \end{cases}
    $$

## Source or original work

    Guoqing Wang, Semigroup rings and algebraically independent sequences with respect to idempotents in commutative semigroups, preprint dated September 23, 2025, version one. Section Five, Conjecture Five dot Three, page twenty-seven.

## Definitions and assumptions

    Write $S$ additively. The positive cyclic subsemigroup $\langle s\rangle=\{ms:m\ge1\}$ has a unique idempotent $e(s)$. Its period is the least positive integer $n$ such that $(m+n)s=ms$ for all sufficiently large $m$. The exponent $\exp(S)$ is the least common multiple of the periods. If $\exp(S)=n$, the splitting condition means that $z^n=1$ has exactly $n$ roots in $K$. The group condition on $\langle a\rangle$ uses an identity in $\langle a\rangle$ itself.
    
    The ordinary semigroup algebra $K[X;S]$ consists of finitely supported linear combinations of the basis vectors $X^s$ with multiplication $X^sX^t=X^{s+t}$. The invariant $d(S,K)$ is the supremum of the lengths of finite sequences $s_1,\ldots,s_\ell$ for which
    
    $$
    \prod_{i=1}^{\ell}\left(X^{s_i}-c_i X^{e(s_i)}\right)\ne 0\qquad\text{in }K[X;S]
    $$
    
    for every independent choice of $c_1,\ldots,c_\ell\in K\setminus\{0\}$. An unbounded set of finite lengths has supremum $\infty$, and the supremum is zero when no positive length qualifies.
    
    Green’s congruence $\mathcal H$ identifies elements whose principal ideals $(a)=\{a\}\cup\{a+c:c\in S\}$ are equal. Write $H_a$ for the class of $a$ and $\bar a$ for its image in $S/\mathcal H$. The relative Davenport constant $D_{\bar a}(S/\mathcal H)$ is the supremum of lengths of sequences with sum $\bar a$ in the quotient that have no proper subsequence with that sum. The empty subsequence has sum equal to the identity when the quotient has an identity.
    
    The Schützenberger translations $\Gamma(H_a)$ are the maps $x\mapsto c+x$ from $H_a$ to itself induced by $c\in S$ with $c+H_a\subseteq H_a$. They are identified as functions and composed as the semigroup operation. Apply the same definition of $d$ to these translations, taking its value to be zero for an empty carrier.
