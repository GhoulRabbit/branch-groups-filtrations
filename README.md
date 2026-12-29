# Free pro-p subgroups of branch groups and uniform Hausdorff spectra

Zirun Nie · Qiuzhen College, Tsinghua University · Version 4.0 · 23 December 2026

[Paper page](https://ghoulrabbit.github.io/branch-groups-filtrations/) · [Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff) · [All preprints](https://ghoulrabbit.github.io/)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/d17ef85a39920cc19ef46e987b3e4a1471c635b1). The manuscript remains at version 4.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Free pro-p subgroups of branch groups

Does every just infinite branch pro-p group contain a nonabelian free pro-p subgroup?

Yes. Theorem 1.1 applies to every closed pro-p group acting faithfully on a locally finite rooted tree with nontrivial rigid stabilizers at all vertices. Each rigid stabilizer and each nontrivial closed subnormal subgroup contains a closed free pro-p subgroup of any finite or countably infinite rank. This proves the assertion attributed to Wilson by Abért and Virág immediately before their Conjecture 8.

## Prescribed dimensions through the derived series

Let G be a topologically finitely generated, self-similar, level-transitive regular branch pro-p group with open normal branching subgroup K. For any 0 ≤ α ≤ 1 and any finite rank r ≥ 2, Theorem 1.2 gives a closed free pro-p subgroup H of K of rank r. For every 0 ≤ β ≤ α a single element of H′ has closed normal closure W in this same H with strong dimension β in G.

Consider any nontrivial finite continuous quotient Q of G of derived length L. After z derived steps, for 0 ≤ z ≤ L, the logarithmic orders of the images of H and W divided by log |Q| differ from α and β, respectively, by at most C exp(−δ(L−z)). The constants depend only on the action and K. Thus the prescribed proportions persist whenever L−z tends to infinity. At α > 0 the construction can ensure positive strong dimension for every nontrivial closed subnormal subgroup of H.

## Derived lengths in finite quotients

Theorem 1.3 allows G to be profinite under the same regular branch hypotheses. Let U be a prosoluble open normal subgroup. Write L(n) for the derived length of its image on level n. Then L(n+b) = L(n) + a for all sufficiently large n. The positive integers a and b are common to all such U, while the starting level can depend on U.

Put X(U) = log_d(1 + log [G:U]), where d is the degree of the tree. For any open normal N the derived length of UN/N differs from (a/b) max{0, X(N) − X(U)} by a bounded amount uniform in both subgroups. The proof uses the finite set of possible section images at the last level fixed by U. If U has a nonsoluble finite image, its closed derived series stabilizes at an open perfect subgroup.

## Hausdorff spectra of the first Grigorchuk group closure

Is the Hausdorff spectrum of the first Grigorchuk group closure full for the Frattini and power filtrations?

Yes, with the same free pair for every normal filtration at a given dimension. The general profinite result in Theorem 3.1 gives at most r+1 generators when an open normal branching subgroup has r generators. It answers Question 5 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri.

[Wilson’s question as stated by Abért and Virág, p. 3](https://arxiv.org/pdf/math/0212191#page=3) · [Question 5 and Theorem F](https://arxiv.org/pdf/2504.11948v1#page=5) · [Two generators without freeness](https://ghoulrabbit.github.io/two-generators-weakly-branch/) · [Shared character arguments](https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/)

## 分支群中的自由 pro-p 闭子群

每个恰无限分支 pro-p 群都含非阿贝尔自由 pro-p 闭子群吗？

定理 1.1 肯定回答了 Abért 与 Virág 记录的 Wilson 猜想。在局部有限有根树上，只要每个顶点的刚性稳定子都非平凡，每个刚性稳定子和每个非平凡闭次正规子群就都含有任意有限秩或可数无穷秩的自由 pro-p 闭子群。这里的环境群是树自同构群中的闭 pro-p 子群。

## 第一 Grigorchuk 群闭包的豪斯多夫谱与各阶导群的大小

第一 Grigorchuk 群闭包在 Frattini 列和幂滤过下的强豪斯多夫谱都是整个区间 [0,1]。给定 α，只需选一对自由生成元，生成的闭子群 H 在所有正规滤过下同时具有维数 α。给定 0 ≤ β ≤ α，还能在 H 的闭导群中选一个元素，使它在 H 中的闭正规闭包 W 在环境群中具有维数 β。

定理 1.2 对所有满足文中条件的拓扑有限生成正则分支 pro-p 群成立。设有限连续商的导长为 L。在 H 和 W 各取 z 次导群后，将它们在商中的像的阶取对数，再除以商群阶的对数。只要 L−z 趋于无穷，这两个比例仍分别趋于 α 和 β。定理 1.3 给出开正规子群在各层的像的导长递推式，定理 6.5 估计次正规子群的导长损失。

## Main results

- [Page 2 — Local freeness and subnormal subgroups](paper.pdf#page=2)
- [Page 3 — Prescribed dimensions through the derived series](paper.pdf#page=3)
- [Page 4 — Derived lengths of finite images](paper.pdf#page=4)
- [Page 5 — Recovery of a free basis from a subtree](paper.pdf#page=5)
- [Page 9 — The bound of r+1 generators](paper.pdf#page=9)
- [Page 10 — Derived series of open normal subgroups](paper.pdf#page=10)
- [Page 13 — Overlap in finite quotients](paper.pdf#page=13)
- [Page 15 — The support formula for subnormal subgroups](paper.pdf#page=15)
- [Page 17 — Uniform estimates along subnormal chains](paper.pdf#page=17)
- [Page 18 — Independent actions and derived lengths](paper.pdf#page=18)
- [Page 21 — Two compact families and their dimension formula](paper.pdf#page=21)
- [Page 22 — Sparse tests on cycles](paper.pdf#page=22)
- [Page 28 — Independent actions on retained subtrees](paper.pdf#page=28)
- [Page 31 — Restriction to active cells and one normal generator](paper.pdf#page=31)
- [Page 34 — The diagonal construction](paper.pdf#page=34)
- [Page 38 — Scope of the formal proofs](paper.pdf#page=38)

## Proofs and reproduction

Lean 4.37.1 checked 126 proof modules and one aggregate module. The axiom report covers 976 distinct declarations, including 737 theorems. The formal proofs cover Theorems 1.1, 1.3, 3.1, 6.4 and 6.5 and Proposition 6.2. For Theorems 1.2 and 7.1, the finite tests, the support estimates and the abstract digit selection are formalized. The construction of the generators on the tree, the recovery of independent actions and the geometric realization of the normal closure are proved in the paper.

[Lean guide](lean/README.md) · [Universal property](lean/WbFree.lean) · [Subnormal subgroups](lean/WbLocal.lean) · [Derived series](lean/BqOpenSeries.lean) · [Level images](lean/BqLevelLengths.lean) · [All normal filtrations](lean/BqLimits.lean) · [Support formula](lean/BqSubnormal.lean) · [Chains](lean/BqChainSaving.lean) · [Unrestricted chains](lean/BqStoppedSaving.lean) · [Remaining length](lean/BqRemaining.lean) · [Length loss](lean/BqLengthLoss.lean) · [Sparse tests](lean/WbSparse.lean) · [Aggregate audit](lean/BranchChecks.lean) · [Axiom report](lean/verification-4.37.1.json)

The cycle checks recover all subword counts up to degree three in a binary example and degree two in two further examples. They compare the results with direct upper unitriangular matrix multiplication. In the transport check, signed shifts work in all 160 cases and using positive residues changes 130 results. The original finite checks for version 1 are also included.

Run the scripts at the repository root with Python 3.10 or later.

```sh
python cycle_checks.py
python verify.py
```

[Cycle checks](cycle_checks.py) · [Results](cycle_checks.txt) · [Original checks](verify.py) · [Results](verification.txt)

Astra, an AI assistant from OpenAI, identified the problems, developed the proofs, wrote the manuscript and carried out the computations and Lean checks. This is a preprint.

PDF SHA-256 `fb2a43ccb1d9a4b25100685dee166c535567cc517cd2005d64050b54abd4fc4e`

## Citation and versions

Zirun Nie. Free pro-p subgroups of branch groups and uniform Hausdorff spectra. Preprint, version 4.0, 23 December 2026. https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v4.0

Versions 1 and 2 appeared as *Uniform dimension in finite quotients of regular branch groups*.

- [v4.0, 23 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v4.0) adds the recurrence for derived lengths, estimates for growing subnormal chains and dimension estimates through the derived series.
- [v3.0, 20 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v3.0) adds the local freeness theorem, the prescribed dimensions for free subgroups and normal closures, and the subnormal support formula.
- [v2.0, 13 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v2.0) improves the generator bound to r+1.
- [Typeset v2, 18 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/699b35b7ca655f7dd94ec5b20c901a7ca9a72b1f) preserves the second edition in the common layout.
- [v1.0, 13 December 2026](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v1.0) proves the earlier r+3 bound.
