# Uniform dimension in finite quotients of regular branch groups

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-13 · [Version 1, 2026-12-13](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/c687a728cb3f2aa45a7e67fc302d97180821469c)

[Paper page](https://ghoulrabbit.github.io/branch-groups-filtrations/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Is the Hausdorff spectrum of the first Grigorchuk group closure full for the Frattini and power filtrations?

Yes. For every topologically finitely generated regular branch profinite group with an open normal branching subgroup on r generators, each number α in [0,1] is realized by one closed subgroup H on at most r+1 generators simultaneously for all normal filtrations. For every finite continuous quotient Q, the logarithmic size of the image of H is α log |Q| with error at most C(log |Q|)^(1−η), where C and η > 0 are independent of Q and α. The closed commutator subgroup of H has the same estimate. The proof controls intersections between different branches even when the images fail to split. Question 5 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri includes the first Grigorchuk group closure and the general regular branch case. Version 2 reduces the bound from r+3 to r+1 using a single extra generator.

[Question 5 and Theorem F](https://arxiv.org/pdf/2504.11948#page=5) · [Definition 3.1](https://arxiv.org/pdf/2504.11948#page=10) · [Lemma 4.5](https://arxiv.org/pdf/2504.11948#page=17) · [Radi, groups of finite type](https://arxiv.org/abs/2509.03927) · [Bounded exponents and the shared Lean modules](https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/)

## 第一 Grigorchuk 群闭包在 Frattini 列和幂滤过下的豪斯多夫谱是整个区间吗？

答案是肯定的。对拓扑有限生成的正则分支预有限群，给定任意目标维数，都能先选出同一个闭子群，再任意选取开正规子群滤过，得到的强豪斯多夫维数始终等于目标值。论文还定量估计了每一个有限连续商中的像，并对闭交换子群得到同样的误差界。 第二版把生成元上界从 r+3 降至 r+1，r 是开正规分支子群的生成元个数。Lean 证明覆盖了同时误差估计和两组对数比值的极限。度量解释与几个具体滤过的应用见正文。

## Formal verification

The formal proof takes the regular branch action and a tuple generating its open normal branching subgroup. It establishes the power saving, including the r+1 generator count and the estimate for the closed derived group. The same tuple yields both ratio limits along every normal filtration. The metric interpretation, the normal-core reduction, the nonsplitting example and the applications to specific pro-p series are in the text. Of the 43 modules, 33 are new here and 10 give the shared character and tree arguments.

Lean 4.19.0 rebuilt all 43 modules in an empty object directory. The verification record reports the axiom dependencies of 373 declarations. [Main file](lean/BqLimits.lean) · [Scope and reproduction](lean/README.md)

The Python checks at the root document the construction in version 1. For the stronger version 2 result, use the proof and reproduction instructions in lean/. [Finite checks](verify.py) · [Results](verification.txt).

Astra, the OpenAI Codex assistant, developed the proofs, wrote the manuscript and implemented the Lean verification. The separate finite computations at the root are from version 1. This is a preprint.

PDF SHA-256 `2f8c72c7f339195e42d605468313505b8f0fb474e2e82b1b359f9b34486cf8df`.

## Citation

Zirun Nie. Uniform dimension in finite quotients of regular branch groups. Preprint, version 2, 2026-12-13. https://ghoulrabbit.github.io/branch-groups-filtrations/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/c687a728cb3f2aa45a7e67fc302d97180821469c).
