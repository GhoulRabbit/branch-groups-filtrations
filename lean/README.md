# Simultaneous index estimates for every finite continuous quotient

Use the namespace `PatternCharacters.RegularTree.Branch`. The alphabet is any finite type X of cardinality d at least two. Automorphisms act on words of **all** finite lengths. The ten Rad modules are shared with [Stabilizer characters of groups of finite type](https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/). The full proof is included here.

## Conclusions and inputs

* [BqAllKernels.lean](BqAllKernels.lean) proves `uniform_dimension`. For a regular branch action and a topological generating tuple of K of length r it gives C > 0 and 0 < η < 1. For every real α in the closed unit interval it gives one tuple of r+1 elements. Its closed span H lies in K. Every open normal kernel N satisfies the lower bound αB − CB^(1−η) for the closed derived group of H and the upper bound αB + CB^(1−η) for H, where B = log [G:N]. The length for U is log [U:U∩N]. This includes N = G and both endpoints.
* [BqLimits.lean](BqLimits.lean) proves `index_growth` and `question_five`. For every decreasing separating sequence of open normal kernels, both relative logarithmic sizes converge to α with the **same** tuple. `from_quotients` also handles arbitrary sequences for which indices tend to infinity.
* [BqSystem.lean](BqSystem.lean) states `System G K c`. G is closed under agreement at every finite level, self-similar and transitive on levels. K is normal in G, contains its level-c stabilizer and admits the child copies. [BqOpen.lean](BqOpen.lean) takes the generating tuple and proves openness of the closed derived subgroup using the uniform bound on powers. [BqKernel.lean](BqKernel.lean) uses kernels stable under G and containing a level stabilizer of G.

## Proof structure

* The tree action, the transport of copies and the subgroup closure arguments are built from RadTree, RadSupport, RadPattern and BqWord. The Rad modules on character obstruction tables and transfer supply the exponent used for K. A separate elementary proof of finiteness appears in the paper.
* [BqCycles.lean](BqCycles.lean) constructs a small set meeting all cycles by omitting one suffix per old orbit. The projection, recording and packing arguments in BqProjection, BqRecord and BqPacking bound the losses in arbitrary normal quotients. No product splitting of the quotient images is assumed.
* [BqMarker.lean](BqMarker.lean), [BqDepth.lean](BqDepth.lean) and [BqDecoder.lean](BqDecoder.lean) implement the powers-of-two shifts and the unused subtree. [BqCompress.lean](BqCompress.lean) combines the diagonal generators with one additional element. The derived subgroup fills all required descendant levels.
* BqDigits and BqCylinders handle the digit choices and the remaining cylinder, including dimensions zero and one. The estimates culminate in BqRelative and BqAllKernels with the actual real power saving.

The metric interpretation of the ratio formula uses Barnea and Shalev. Reduction to a normal branching subgroup, the explicit nonsplitting example and the applications to named series are in the paper. The Python program at the repository root records finite tests of the earlier construction in version 1. The verification command below checks version 2.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 373 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

