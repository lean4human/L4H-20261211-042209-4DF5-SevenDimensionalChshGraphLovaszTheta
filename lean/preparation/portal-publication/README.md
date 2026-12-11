# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lovász theta number of the seven-dimensional CHSH orthogonality graph

## Original statement

    Determine the exact Lovász theta number of the 343-vertex CHSH orthogonality graph constructed by Howard, Brennan and Vala for two seven-level systems. The formal target asks for a certificate of the exact value $\frac{7}{2}(7+\sqrt{7})$, obtained by matching upper and lower bounds for the semidefinite program.

## Source or original work

    Mark Howard, Eoin Brennan and Jiri Vala, Quantum Contextuality with Stabilizer States, Entropy 15(6), 2340–2362, 2013. In the first arXiv version, the authors report the missing value in Section 3.2 on page 17 and in Table 5 on page 18.

## Definitions and assumptions

    Use the vertex set $V=\mathbb{F}_7^3$. A vertex $v=(j,k,a)$ labels the tensor product of the spectral projectors of Alice's observable $A_j$ and Bob's observable $B_k$ with eigenvalues $\omega^a$ and $\omega^{b(v)}$, where $\omega=\exp(2\pi i/7)$ and $b(v)=-jk-a$. The observables are those in equation 67 of the source. The projectors are distinct, and adjacency is orthogonality of their ranges. In these coordinates, $v=(j,k,a)$ and $w=(j',k',a')$ are adjacent exactly when
    $$
    (j=j'\ \land\ a\ne a')\ \lor\ (k=k'\ \land\ b(v)\ne b(w)).
    $$
    Use the Lovász theta convention in which
    $$
    \vartheta(G)=\max\left\{\sum_{v,w\in V}M_{vw}\ \middle|\ M\in\mathbb{R}^{V\times V},\ M=M^{\mathsf T}\succeq0,\ \operatorname{tr}M=1,\ M_{vw}=0\ \text{for all }vw\in E(G)\right\}.
    $$
