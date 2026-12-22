# Free pro-p subgroups of branch groups and uniform Hausdorff spectra

Zirun Nie · Qiuzhen College, Tsinghua University · Version 3.0 · 20 December 2026

[Paper page](https://ghoulrabbit.github.io/branch-groups-filtrations/) · [Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff) · [All preprints](https://ghoulrabbit.github.io/)

## Free pro-p subgroups of branch groups

Does every just infinite branch pro-p group contain a nonabelian free pro-p subgroup?

Yes. In a closed pro-p group acting faithfully on a locally finite rooted tree, suppose every vertex has a nontrivial rigid stabilizer. Then each rigid stabilizer and each nontrivial closed subnormal subgroup contains a closed free pro-p subgroup of every finite or countably infinite rank. This proves the assertion attributed to Wilson by Abért and Virág. Their Conjecture 8 asks about all positive-dimensional closed subgroups of the iterated wreath product. It is a different question.

## Prescribed dimensions of free pro-p pairs

Can a free pro-p pair realize an arbitrary strong Hausdorff dimension?

Let G be a topologically finitely generated regular branch pro-p group. For any 0 ≤ α ≤ 1 there is a closed free pro-p subgroup H of rank two in the branching subgroup. For every 0 ≤ β ≤ α one element of the closed derived subgroup H′ has closed normal closure W in H with dimension β in G. In every finite continuous quotient Q of G the logarithmic sizes of the images of H, H′ and W differ from α log |Q|, α log |Q| and β log |Q| by at most C(log |Q|)^(1−η). The constants are uniform. At α > 0 all relative dimensions in [0,1] thus occur for the same H and every filtration induced from G.

## Hausdorff spectra of the first Grigorchuk group closure

Is the Hausdorff spectrum of the first Grigorchuk group closure full for the Frattini and power filtrations?

Yes, with the same free pair for every normal filtration at a given dimension. The general profinite result in Theorem 3.1 gives at most r+1 generators when an open normal branching subgroup has r generators. It answers Question 5 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri.

[Wilson’s question as stated by Abért and Virág, p. 3](https://arxiv.org/pdf/math/0212191#page=3) · [Question 5 and Theorem F](https://arxiv.org/pdf/2504.11948v1#page=5) · [Two generators without freeness](https://ghoulrabbit.github.io/two-generators-weakly-branch/) · [Shared character arguments](https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/)

## 分支群中的自由 pro-p 闭子群

每个恰无限分支 pro-p 群都含非阿贝尔自由 pro-p 闭子群吗？

答案是肯定的。只要闭 pro-p 树群在每个顶点都有非平凡的刚性稳定子，每个刚性稳定子和每个非平凡闭次正规子群都含有任意有限秩或可数无穷秩的自由 pro-p 闭子群。证明从有限轨道上两次作用的差值读出指定子序列的出现次数模 p。

## 第一 Grigorchuk 群闭包在两类滤过下的豪斯多夫谱

第一 Grigorchuk 群闭包在 Frattini 列和幂滤过下的豪斯多夫谱是整个区间吗？

对每个 α ∈ [0,1]，可选定一个秩二自由 pro-p 闭子群 H，使它在所有开正规滤过下的强豪斯多夫维数同时为 α。任给 β ∈ [0,α]，还可从 H 的闭导群中选出一个元素，使它在 H 里的闭正规闭包在环境群中的维数同时为 β。这个结论适用于所有拓扑有限生成的正则分支 pro-p 群。

## Main results

- [Page 1 — Local freeness and subnormal subgroups](paper.pdf#page=1)
- [Page 3 — Free pairs and one normal generator](paper.pdf#page=3)
- [Page 4 — Scattered subwords and finite actions](paper.pdf#page=4)
- [Page 7 — The regular branch bound of r+1 generators](paper.pdf#page=7)
- [Page 10 — Controlling overlap in finite quotients](paper.pdf#page=10)
- [Page 12 — Transferring saturation down a subnormal chain](paper.pdf#page=12)
- [Page 15 — Two compact families and their dimension formula](paper.pdf#page=15)
- [Page 16 — Sparse tests on cycles](paper.pdf#page=16)
- [Page 22 — Independent actions on retained subtrees](paper.pdf#page=22)
- [Page 25 — Prescribing the support of one normal closure](paper.pdf#page=25)
- [Page 28 — The diagonal construction](paper.pdf#page=28)
- [Page 32 — Scope of the formal proofs](paper.pdf#page=32)

## Proofs and reproduction

Lean 4.19.0 checked 88 modules with axiom reports for 567 declarations. The formal proofs cover the local free subgroup theorem with continuous extension to pro-p targets, the finite action test on towers of cyclic lifts, the earlier r+1 generator bound and the support limit for subnormal subgroups of saturated groups. They also give an abstract selection theorem for the digits in Section 11. The simultaneous geometric construction of the free pair and the element of prescribed normal dimension is proved in the paper.

[Lean guide](lean/README.md) · [Universal property](lean/WbFree.lean) · [Subnormal subgroups](lean/WbLocal.lean) · [Sparse tests](lean/WbSparse.lean) · [All normal filtrations](lean/BqLimits.lean) · [Support formula](lean/BqSubnormal.lean) · [Axiom report](lean/verification.txt)

The cycle checks recover all subword counts up to degree three in a binary example and degree two in two further examples. They compare the results with direct upper unitriangular matrix multiplication. In the transport check, signed shifts work in all 160 cases and using positive residues changes 130 results. The original finite checks for version 1 are also included.

Run the scripts at the repository root with Python 3.10 or later.

```sh
python cycle_checks.py
python verify.py
```

[Cycle checks](cycle_checks.py) · [Results](cycle_checks.txt) · [Original checks](verify.py) · [Results](verification.txt)

Astra, an AI assistant from OpenAI, identified the problems, developed the proofs, wrote the manuscript and carried out the computations and Lean checks. This is a preprint.

PDF SHA-256 `4f6d4c49dfc4565c34e0662fbcdbb3023b89b08e795c9ff4354e275959b3f82f`

## Citation and versions

Zirun Nie. Free pro-p subgroups of branch groups and uniform Hausdorff spectra. Preprint, version 3.0, 20 December 2026. https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v3.0

Earlier editions appeared as *Uniform dimension in finite quotients of regular branch groups*.

- [v3.0, 20 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v3.0) adds the local freeness theorem, the prescribed dimensions for free subgroups and normal closures, and the subnormal support formula.
- [v2.0, 13 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v2.0) improves the generator bound to r+1.
- [Typeset v2, 18 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/699b35b7ca655f7dd94ec5b20c901a7ca9a72b1f) preserves the second edition in the common layout.
- [v1.0, 13 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v1.0) proves the earlier r+3 bound.
