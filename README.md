# Uniform dimension in finite quotients of regular branch groups

Zirun Nie · Qiuzhen College, Tsinghua University · 13 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/branch-groups-filtrations/) · [TeX source](paper.tex)

## Is the Hausdorff spectrum of the first Grigorchuk group closure full for the Frattini and power filtrations?

Yes. For every topologically finitely generated regular branch profinite group with an open normal branching subgroup on r generators, each number α in [0,1] is realized by one closed subgroup H on at most r+3 generators simultaneously for all normal filtrations.

For every finite continuous quotient Q, the logarithmic size of the image of H is α log |Q| with error at most C(log |Q|)^(1−η), where C and η > 0 are independent of Q and α. The closed commutator subgroup of H has the same estimate. The proof controls intersections between different branches even when the images fail to split.

## 第一 Grigorchuk 群闭包在 Frattini 列和幂滤过下的豪斯多夫谱是整个区间吗？

答案是肯定的。对拓扑有限生成的正则分支预有限群，给定任意目标维数，都能先选出同一个闭子群，再任意选取开正规子群滤过，得到的强豪斯多夫维数始终等于目标值。论文还定量估计了每一个有限连续商中的像，并对导子群得到同样的误差界。

## Relation to earlier work

This answers Question 5 on page 5 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri. Their Theorems B and F cover level and nice filtrations in the indicated settings and specific central series of the Grigorchuk closure. The proof here controls the loss from identifying different branches, and obtains a uniform power saving and a depth bound in the antichain construction.

[Question 5 and Theorem F](https://arxiv.org/pdf/2504.11948#page=5) · [Definition 3.1](https://arxiv.org/pdf/2504.11948#page=10) · [Lemma 4.5](https://arxiv.org/pdf/2504.11948#page=17) · [Radi, groups of finite type](https://arxiv.org/abs/2509.03927)

## Verification and scope

The program checks 74 conditional orbit means on binary trees, 864 fixed point comparisons in nonabelian products, 4,550 translated intersections, 90 commutator computations with nontrivial sections, and 35,392 boundary estimates. The uniform estimates and the profinite argument are proved in the text.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, the OpenAI Codex assistant, developed the construction and proofs, wrote the paper and ran the finite checks. This is a preprint without peer review or formal verification.

PDF SHA-256 `4aab61e3e28246f9c0b74a00113c8ce686b52d0cab8df406a2d22bafe1c1ea02`.

## Citation

Zirun Nie. Uniform dimension in finite quotients of regular branch groups. Preprint, version 1.0, 13 December 2026. https://ghoulrabbit.github.io/branch-groups-filtrations/
