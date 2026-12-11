# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can the Weyl–Bloch one-norm detect entanglement in arbitrary local dimension?

## Original statement

    For every integer $d\ge 2$, does there exist a real threshold $c_d$ satisfying both conditions below?
    
    $$
    \forall \rho\in\mathcal D_d,\quad L_d(\rho)>c_d\ \Longrightarrow\ \rho\notin\mathrm{Sep}_d.
    $$
    
    $$
    \exists \rho\in\mathcal D_d,\quad L_d(\rho)>c_d.
    $$

## Source or original work

    Tobias C. Sutter, Christopher Popp, and Beatrix C. Hiesmayr pose this question on page ten in Section Six of Group-Theoretic Perspective on the PPT and Realignment Criteria in the Magic Simplex for Bipartite Qutrits, Physical Review A 113, 032440 (2026).

## Definitions and assumptions

    Let $\mathcal D_d$ be the set of density matrices on $\mathbb C^d\otimes\mathbb C^d$. A density matrix is positive semidefinite and has trace one. Let $\mathrm{Sep}_d\subseteq\mathcal D_d$ consist of the states that are finite convex combinations $\rho=\sum_{s=1}^m p_s\,\sigma_s\otimes\tau_s$, where $p_s\ge 0$, $\sum_{s=1}^m p_s=1$, and $\sigma_s,\tau_s$ are density matrices on $\mathbb C^d$.
    
    Set $\omega_d=e^{2\pi\mathrm{i}/d}$ and let $\{|q\rangle\}_{q=0}^{d-1}$ be the computational basis. For $k,l\in\{0,\ldots,d-1\}$ define
    $$
    W_{k,l}=\sum_{q=0}^{d-1}\omega_d^{qk}|q\rangle\langle q+l|,
    $$
    with $q+l$ taken modulo $d$. Using all $d^4$ coefficients, including the identity coefficient, define
    $$
    \beta_{ij,kl}(\rho)=\operatorname{Tr}\!\left(\rho(W_{i,j}\otimes W_{k,l})^\dagger\right),
    \qquad
    L_d(\rho)=\sum_{i,j,k,l=0}^{d-1}|\beta_{ij,kl}(\rho)|.
    $$
