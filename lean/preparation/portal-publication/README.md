# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hirche–George–Nuradha–Wilde’s question on separating complete and conditional contraction by a faithful divergence

## Original statement

    Does there exist a faithful quantum divergence $D$ and a finite-dimensional quantum channel $\mathcal N:A\to B$ such that $\eta_D^c(\mathcal N)<\eta_D^\Delta(\mathcal N)$?
    
    For each finite-dimensional quantum reference system $R$ and each pair of density operators $\rho_{RA},\sigma_{RA}$, set $\rho'=(\operatorname{id}_R\otimes\mathcal N)(\rho_{RA})$, $\sigma'=(\operatorname{id}_R\otimes\mathcal N)(\sigma_{RA})$, and $m=D(\rho_R\Vert\sigma_R)$, with $\rho_R,\sigma_R$ the reference marginals. The complete and conditional coefficients are
    $$
    \eta_D^c(\mathcal N)=
    \sup_{\substack{R,\rho_{RA},\sigma_{RA}\\\rho_R=\sigma_R}}
    \frac{D(\rho'\Vert\sigma')}{D(\rho_{RA}\Vert\sigma_{RA})},
    \qquad
    \eta_D^\Delta(\mathcal N)=
    \sup_{R,\rho_{RA},\sigma_{RA}}
    \frac{D(\rho'\Vert\sigma')-m}{D(\rho_{RA}\Vert\sigma_{RA})-m}.
    $$

## Source or original work

    Christoph Hirche, Ian George, Theshani Nuradha, and Mark M. Wilde, “Conditional contraction coefficients and their applications to quantum networks,” arXiv:2608.27171v1 (27 August 2026). §9, second bullet, p. 72, beginning “Can we find a concrete example”; restated at the end of §5.1, p. 42.

## Definitions and assumptions

    The divergence is a real-valued family on pairs of states of every finite-dimensional quantum system. It satisfies $D(\rho\Vert\sigma)\ge0$, $D(\rho\Vert\sigma)=0\iff\rho=\sigma$, and data processing under every completely positive trace-preserving map between finite-dimensional quantum systems. Density operators are positive semidefinite with trace one. The channel $\mathcal N$ is completely positive and trace preserving, so applying it leaves both reference marginals unchanged. Each supremum uses only ratios with strictly positive finite denominators, and its value is zero when there are no such ratios. The reference dimension is unbounded over the finite dimensions.

## Source attribution

Authors: Christoph Hirche, Ian George, Theshani Nuradha, Mark M. Wilde

Location: §9, second bullet, p. 72, beginning “Can we find a concrete example”; restated at the end of §5.1, p. 42.

Hirche, George, Nuradha, and Wilde prove a separation for the hockey-stick divergence in Proposition 10 and ask about faithful divergences. TrureTuring gives a complete formal construction using squared trace distance and a binary measure-and-prepare channel, with bounds uniform over all finite quantum references for the complete coefficient.

Previous manuscript commit: `da67402bc588bd391eda7480c811841031331563`

## 中文题面

是否存在忠实量子散度 $D$ 和有限维量子信道 $\mathcal N:A\to B$，使得 $\eta_D^c(\mathcal N)<\eta_D^\Delta(\mathcal N)$？

对每个有限维量子参照系统 $R$ 和每对密度算符 $\rho_{RA},\sigma_{RA}$，令 $\rho'=(\operatorname{id}_R\otimes\mathcal N)(\rho_{RA})$，$\sigma'=(\operatorname{id}_R\otimes\mathcal N)(\sigma_{RA})$，并令 $m=D(\rho_R\Vert\sigma_R)$，其中 $\rho_R,\sigma_R$ 是参照系统上的边缘态。完全收缩系数与条件收缩系数分别为
$$
\eta_D^c(\mathcal N)=
\sup_{\substack{R,\rho_{RA},\sigma_{RA}\\\rho_R=\sigma_R}}
\frac{D(\rho'\Vert\sigma')}{D(\rho_{RA}\Vert\sigma_{RA})},
\qquad
\eta_D^\Delta(\mathcal N)=
\sup_{R,\rho_{RA},\sigma_{RA}}
\frac{D(\rho'\Vert\sigma')-m}{D(\rho_{RA}\Vert\sigma_{RA})-m}.
$$
