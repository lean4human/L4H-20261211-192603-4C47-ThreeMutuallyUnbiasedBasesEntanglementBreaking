# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Siudzińska’s entanglement-breaking conjecture for three mutually unbiased bases

## Original statement

    Let $d\ge 3$ be an integer. Take any three orthonormal bases $(u_{\alpha,k})_{k=1}^d$ of $\mathbb C^d$, indexed by $\alpha=1,2,3$, which are pairwise mutually unbiased. Thus $|\langle u_{\alpha,k},u_{\beta,\ell}\rangle|^2=1/d$ whenever $\alpha\ne\beta$. Write $P_{\alpha,k}=u_{\alpha,k}u_{\alpha,k}^*$ and set $\Phi_\alpha(X)=\sum_{k=1}^dP_{\alpha,k}XP_{\alpha,k}$ and $\Phi_0(X)=\operatorname{Tr}(X)I_d/d$.
    
    For any real eigenvalues $\lambda_1,\lambda_2,\lambda_3,\lambda_4$, set $s=\lambda_1+\lambda_2+\lambda_3+(d-2)\lambda_4$ and consider the trace-preserving generalized Pauli map
    $$
    \Lambda(X)=\lambda_4 X+\sum_{\alpha=1}^3(\lambda_\alpha-\lambda_4)\Phi_\alpha(X)
    +\bigl(1-\lambda_1-\lambda_2-\lambda_3+2\lambda_4\bigr)\Phi_0(X).
    $$
    Assume complete positivity, which here is the condition $-1/(d-1)\le s\le 1+d\min_{1\le\alpha\le4}\lambda_\alpha$, and assume $\lambda_\alpha\ge 0$ for each $\alpha=1,2,3,4$.
    
    Does $s\le 1$ imply that $\Lambda$ is entanglement breaking for every such choice of dimension, bases and eigenvalues? Equivalently, must the normalized Choi state
    $$
    J(\Lambda)=\frac1d\sum_{i,j=1}^d E_{ij}\otimes\Lambda(E_{ij})
    $$
    be a finite convex combination of states $(uu^*)\otimes(vv^*)$ with unit vectors $u,v\in\mathbb C^d$? Here $E_{ij}$ are the standard matrix units.

## Source or original work

    Katarzyna Siudzińska, Geometry of generalized Pauli channels, Physical Review A 101, 062323 (2020). See page five, the third subsection of Section Four, Equation Thirty-One and the paragraph immediately following it.

## Definitions and assumptions

    The integer dimension is $d\ge 3$. The three bases are arbitrary pairwise mutually unbiased orthonormal bases of $\mathbb C^d$. The map is trace preserving and completely positive, and all four eigenvalues are nonnegative. The fourth eigenvalue has weight $d-2$ in the bound.
