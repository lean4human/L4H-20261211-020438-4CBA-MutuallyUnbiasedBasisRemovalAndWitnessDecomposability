# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can removing mutually unbiased bases make a decomposable witness nondecomposable?

## Original statement

    For positive integers $d$ and $m$, let $B_0,\ldots,B_{m-1}$ be pairwise mutually unbiased orthonormal bases of $\mathbb C^d$, with $B_0$ the computational basis. Write $J=\{0,\ldots,m-1\}$ and $P_{\alpha i}=|i_\alpha\rangle\langle i_\alpha|$ for the projector onto the indexed vector of $B_\alpha$. For a shift $s$ modulo $d$ and a set $T\subseteq J$ containing $0$, use the partially transposed witness construction of the paper,
    $$
    W^\Gamma(T,s)=
    \frac{d+|T|-1}{d}I
    -\sum_{\ell=0}^{d-1}P_{0\ell}\otimes P_{0,\ell+s}
    -\sum_{\alpha\in T\setminus\{0\}}\sum_{i=0}^{d-1} P_{\alpha i}\otimes\overline{P_{\alpha i}} .
    $$
    Do there exist such $d,m$, bases and a shift $s$, together with a proper subset $S\subsetneq J$ containing $0$, for which $W^\Gamma(J,s)$ is a decomposable entanglement witness and $W^\Gamma(S,s)$ is a nondecomposable entanglement witness?

## Source or original work

    Joonwoo Bae, Anindita Bera, Dariusz Chruściński, Beatrix C. Hiesmayr and Daniel McNulty. How many mutually unbiased bases are needed to detect bound entangled states? Journal of Physics A: Mathematical and Theoretical 55 (2022), 505303. DOI 10.1088/1751-8121/acaa16. The question is posed in the final paragraph of Section IX, on page 8 of arXiv version 2.

## Definitions and assumptions

    For all distinct $\alpha,\beta$ and all $i,j$, mutual unbiasedness means $|\langle i_\alpha\mid j_\beta\rangle|^2=1/d$. Conjugation and partial transpose on the second subsystem are taken in the computational basis. The index $\ell+s$ is reduced modulo $d$. Deleting measurements keeps the computational setting, its outcome pairing and all other retained settings. The identity in the witness acts on $\mathbb C^d\otimes\mathbb C^d$.
    
    A Hermitian operator is decomposable if it is of the form $A+B^\Gamma$ with $A,B\succeq 0$. Equations (2) and (3) give nonnegative expectations on all separable states for both operators in the question. For the larger family the entanglement-witness condition also requires a strictly negative eigenvalue. For the smaller family nondecomposability already implies this condition.
