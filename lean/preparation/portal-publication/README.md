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

## Source attribution

Authors: Guoqing Wang

Location: September 2025 preprint, version one. Section Five, Conjecture Five dot Three, page twenty-seven. The definitions are in Section Two, pages four through nine. The quotient-image notation is in Theorem Three dot One, page ten.

Guoqing Wang posed the conjecture in the 2025 preprint and proved the upper bound in Theorem Three dot Two. The cited TrureTuring Lean theorem refutes the equality with a six-element commutative semigroup over the rationals.

Previous manuscript commit: `04327a35e8e02b3331063ef6ce62b1354f14d2b1`

## 中文题面

设 $S$ 为有限交换半群，$K$ 为域。假定 $K$ 是 $S$ 的分裂域，或者存在素数 $p$ 使得 $\operatorname{char}K=p$ 且 $\exp(S)$ 是 $p$ 的幂。下式是否总成立？

$$
d(S,K)=\max_{a\in S}\left\{\varepsilon_a D_{\bar a}(S/\mathcal H)+d\bigl(\Gamma(H_a),K\bigr)\right\},
\qquad
\varepsilon_a=
\begin{cases}
0 & \text{若 }\langle a\rangle\text{ 是群},\\
1 & \text{在其余情形}.
\end{cases}
$$

## 中文假设

用加法记 $S$ 的运算。正循环子半群 $\langle s\rangle=\{ms:m\ge1\}$ 有唯一的幂等元 $e(s)$。其周期是使 $(m+n)s=ms$ 对所有充分大的 $m$ 成立的最小正整数 $n$。指数 $\exp(S)$ 是各周期的最小公倍数。若 $\exp(S)=n$，分裂条件意指方程 $z^n=1$ 在 $K$ 中恰有 $n$ 个根。判定 $\langle a\rangle$ 是否为群时，单位元必须属于 $\langle a\rangle$。

普通半群代数 $K[X;S]$ 由基向量 $X^s$ 的有限支撑线性组合构成，基向量乘法为 $X^sX^t=X^{s+t}$。常数 $d(S,K)$ 是满足下列条件的有限序列 $s_1,\ldots,s_\ell$ 的长度上确界。对每个位置独立任取非零系数 $c_1,\ldots,c_\ell\in K\setminus\{0\}$，都有

$$
\prod_{i=1}^{\ell}\left(X^{s_i}-c_i X^{e(s_i)}\right)\ne 0\qquad\text{于 }K[X;S].
$$

若这些有限长度无界，上确界为 $\infty$。若没有符合条件的正长度，上确界为零。

格林同余 $\mathcal H$ 将生成相同主理想 $(a)=\{a\}\cup\{a+c:c\in S\}$ 的元素等同。记 $H_a$ 为 $a$ 的同余类，$\bar a$ 为其在 $S/\mathcal H$ 中的像。相对达文波特常数 $D_{\bar a}(S/\mathcal H)$ 是商半群中总和为 $\bar a$ 且无真子序列具有同一总和的序列长度的上确界。若商半群有单位元，空子序列的和取该单位元。

舒岑贝格平移 $\Gamma(H_a)$ 由从 $H_a$ 到自身的映射 $x\mapsto c+x$ 组成，其中 $c\in S$ 满足 $c+H_a\subseteq H_a$。相同的函数视为同一元素，运算为映射复合。对这个平移半群应用同一个 $d$ 的定义，底集为空时取值为零。
