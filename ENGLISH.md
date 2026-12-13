# How to read the results

[Zenodo collection v1.0.0](https://doi.org/10.5281/zenodo.25149212) · [All versions](https://doi.org/10.5281/zenodo.25149211)

[Five linked studies of attachments, packings and deletion](studies/README.md#english-guide)

[中文总览](README.md) · [Theorems and Lean declarations](THEOREMS.md) · [Pinned sources and DOIs](ARCHIVE.md) · [Citation guide](CITATION.md)

Fix a finite simple graph $H$. The threshold $g(H,k)$ is the least $N$ such that for **every** $n\ge N$ and **every** ordered vector of $k$ nonnegative integers summing to $\binom{n}{2}$, some edge colouring of $K_n$ realizes the prescribed counts exactly and avoids a rainbow copy of $H$. A copy need not be induced. All its edges must have distinct colours, even across components. If no such threshold exists, set it to infinity. See [Wu and Yan, Definition 1.3 and Problem 1.5](https://arxiv.org/pdf/2309.05606v1#page=2).

## A family with infinitely many growth rates

Let $T_m$ be a loose chain of $m$ triangles. Consecutive triangles share one vertex, all these joints are distinct, and nonconsecutive triangles are disjoint. For each fixed integer $r\ge2$,

$$
g(T_{2r},k),\ g(T_{2r+1},k)=\Theta_r(k^{1+1/(2r+1)}).
$$

Every rate in a later pair divided by a rate in an earlier pair tends to zero. This concerns the actual least thresholds of fixed graphs. Start with the [paper](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/PAPER.md), the [Lean statement](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/Rainbow/Law92.lean#L69) and the [ratio theorem](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/Rainbow/Law92.lean#L136).

## Three further questions

* **Which powers occur?** A connected graph of degeneracy two realizes $1+1/d$ for each integer $d\ge4$. The [construction](https://github.com/QingCaiA/rainbow-quota-spectrum/blob/084253e8b56743a79bafb16fb6e4661e3f1553e7/PAPER.md) and the [rooted replacement rule](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/PAPER.md) leave open the case $13/11$ for general fixed targets.
* **Can local data predict gluing?** For every fixed radius, the [rooted examples](https://github.com/QingCaiA/rainbow-rooted-forests/blob/5b49129f5ec26d570023dbf14532559660ad52d3/PAPER.md) have isomorphic neighbourhoods but strictly separated orders after the same attachment.
* **What survives deletion?** Choose the exact colouring first, then remove vertices. The [three-triangle test](https://github.com/QingCaiA/rainbow-deletion-inversion/blob/cd3d1197bad95beb6f2733912936491b671ff49d/PAPER.md) characterizes when a budget preserves the order for every fixed loose chain.

The index links the original papers, formal statements, source commits, proof logs and archival identifiers. Consult the linked reports for the scope of each claim. OpenAI Codex contributed to the research and preparation of these materials. The records do not establish priority or external peer review.
