# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jenzer's conjecture on the permuted rotor-loop formula without the star condition

## Original statement

    Let $V$ be a finite-dimensional real vector space with a nondegenerate quadratic form $q$, and let $\mathrm{Cl}(V,q)$ be its Clifford algebra. For any integer $k\ge 1$, suppose $B_1,\ldots,B_k$ are homogeneous grade-two bivectors with
    
    $$
    B_i^2=-1,\qquad B_iB_j=-B_jB_i\quad(i\ne j).
    $$
    
    For arbitrary real angles $\theta_1,\ldots,\theta_k$ set $c_i=\cos(\theta_i/2)$, $s_i=\sin(\theta_i/2)$, $w_i=s_i^2$ and $U_i=c_i+s_iB_i$. For any permutation $\tau$ of $\{1,\ldots,k\}$ define the ordered rotor loop
    
    $$
    \Theta_k(\tau)=(U_1\cdots U_k)(\widetilde U_{\tau(1)}\cdots\widetilde U_{\tau(k)}),
    $$
    
    where $\widetilde U_i$ is Clifford reversion. Write $\langle x\rangle_0$ for the scalar (grade-zero) part of $x$, and set
    
    $$
    \begin{aligned}
    \eta(m)&=(-1)^m(-1)^{m(m+1)/2},\\
    \iota(\tau,S)&=\#\{(i,j)\in S\times S:i<j,\ \tau^{-1}(i)>\tau^{-1}(j)\}.
    \end{aligned}
    $$
    
    Prove the permuted rotor-loop formula without assuming the star condition.
    
    $$
    \left\langle\Theta_k(\tau)\right\rangle_0
    =\sum_{S\subseteq\{1,\ldots,k\}}
    \eta(|S|)(-1)^{\iota(\tau,S)}
    \prod_{i\in S}w_i\prod_{i\notin S}(1-w_i).
    $$

## Source or original work

    Nik Jenzer, Star-Ordered Rotor Loops in Clifford Algebras, arXiv:2610.21593v1, 15 October 2026. DOI 10.48550/arXiv.2610.21593. §5.4, Theorem 5.5, p. 18, and the scope remark on p. 19 (rendered Remark 5.5, cited as Remark 5.7 in §8.2).

## Definitions and assumptions

    The quadratic form can have any nondegenerate signature. Reversion is the algebra anti-automorphism fixing every vector of $V$, so $\widetilde U_i=c_i-s_iB_i$. Products over empty index sets equal $1$. The star condition requires $\langle B_{i_1}\cdots B_{i_m}\rangle_0=0$ for every nonempty increasing subset $i_1<\cdots<i_m$. The family may violate this condition. The angles may take any real values.
