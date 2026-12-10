# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniqueness of the upper-boundary joint instrument for a noisy sharp meter and a depolarizing channel

## Original statement

    For the parameters above, put
    $$
    a_2(t)=\frac{\sqrt{t(d^2-1)+1}-\sqrt{1-t}}{d},
    \qquad b(t)=\sqrt{1-t}.
    $$
    and define the outcome maps of the instrument from Eq. (43) by
    $$
    \widetilde{\mathcal J}^{(t)}_x(\rho)=\frac{1}{d}\Bigl[
     b(t)^2\operatorname{tr}(\rho Q(x))\mathbf{1}
     +a_2(t)b(t)\bigl(\rho Q(x)+Q(x)\rho\bigr)+a_2(t)^2\rho
    \Bigr].
    $$
    
    For every such $d$, basis and $t$, is $\widetilde{\mathcal J}^{(t)}$ the unique joint instrument for $Q_s$ and $I_t$? Equivalently, for every family of complex-linear outcome maps $(J_x)_x$, does it satisfy the complete positivity and marginal conditions exactly when $J_x=\widetilde{\mathcal J}^{(t)}_x$ for every $x$? The quantifier includes instruments of any covariance type.

## Source or original work

    C. Carmeli, T. Heinosaari and A. Toigo, arXiv:2502.19871v1, §5, pp. 32–33, upper-boundary uniqueness question after the proof of Theorems 2 and 4.

## Definitions and assumptions

    Let $d\ge 2$ be an integer, let $(\varphi_x)_{x=0}^{d-1}$ be any orthonormal basis of $\mathbb{C}^d$, and write $\mathbf{1}$ for the identity matrix. Define the basis projections, the noisy meter, and the depolarizing channel by
    $$
    Q(x)=|\varphi_x\rangle\langle\varphi_x|,\qquad
    Q_s(x)=sQ(x)+\frac{1-s}{d}\mathbf{1},\qquad
    I_t(\rho)=t\rho+\frac{1-t}{d}\operatorname{tr}(\rho)\mathbf{1}.
    $$
    Take the parameters on the upper boundary of the extended compatibility region.
    $$
    -\frac{1}{d^2-1}\le t\le 1,\qquad
    s=s_{\max}(t)=\frac{(d^2-2)(1-t)+2\sqrt{(1-d^2)t^2+(d^2-2)t+1}}{d^2}.
    $$
    A joint instrument for $Q_s$ and $I_t$ is a family of completely positive complex-linear maps $J_x:M_d(\mathbb{C})\to M_d(\mathbb{C})$, indexed by $0\le x<d$, with the following marginals. The trace identity is on all matrices $\rho\in M_d(\mathbb{C})$.
    $$
    \sum_x J_x=I_t,\qquad
    \operatorname{tr}(J_x(\rho))=\operatorname{tr}(\rho Q_s(x))
    \quad\text{for all }x,\rho.
    $$
