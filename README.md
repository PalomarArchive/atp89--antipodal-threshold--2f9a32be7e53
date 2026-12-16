# Exact antipodal separation by adaptive continuous measurements

Amos Poznanski · 16 December 2026 · Apache-2.0

A measurement must be continuous in the unknown input once the earlier scalar answers are fixed. The rule choosing the next function may be discontinuous in those answers. On any origin-centered sphere of positive radius in a real normed space of finite dimension m, exactly **ceil(log₂(m + 1))** measurements suffice and are necessary to tell every x from −x. This addresses [Remark 6 of Ullrich's preprint](https://arxiv.org/abs/2610.33781v1). It does not settle recovery to arbitrary accuracy.

## Results compared

1. **ContMeasurements.exists_global_antipode_separator** constructs a scheme whenever m < 2ⁿ. List the coordinates in a linear chart and pad with zero scores to length 2ⁿ. Subtract the maximum of the right half from that of the left. Keep the winning half, breaking ties to the left. Equal transcripts would leave a common maximizer for x and −x. It would also minimize the original list, forcing every score to equal zero.
2. **ContMeasurements.antipodal_threshold** combines the construction with Mario Ullrich's formalized antipodal coincidence theorem for 2ⁿ ≤ m. It gives the exact equivalence with the ceiling logarithm, including dimension zero where the positive-radius sphere is empty.
3. **ContMeasurements.separator_iff_odd** gives an exact criterion for compact symmetric subsets K of a normed additive commutative group. A separator of length n exists exactly when an ambient continuous odd map to 2ⁿ − 1 real coordinates avoids zero on K. The forward direction uses Ullrich's split cover and odd map. For the converse, compose the constructed scheme with the odd map.

[Separation.tex](Separation.tex) gives the informal argument, including its connection to the Krasnosel'skii genus. The paper's intrinsic extension step, perturbation estimate and Euclidean reconstruction bound are outside the formal claim. Earlier continuous bisection and entropy bounds offer an alternative route to sufficiency. We make no priority claim for bisection.

## Verification

The Lean and Mathlib versions are pinned. In a clean checkout with Lean installed run

```sh
lake exe cache get Mathlib.Analysis.InnerProductSpace.EuclideanDist Mathlib.Analysis.Normed.Module.Connected Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Topology.MetricSpace.Thickening Mathlib.Analysis.Normed.Group.Pointwise Mathlib.Algebra.Group.EvenFunction Mathlib.Data.Nat.Log Mathlib.Data.Fin.Tuple.Basic Mathlib.Order.Preorder.Chain Mathlib.Data.Finset.Powerset Mathlib.Algebra.BigOperators.Ring.Nat Mathlib.Data.Int.Interval Mathlib.Data.Fintype.Pi Mathlib.Data.Finset.Max Mathlib.Algebra.Group.Pointwise.Finset.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset
lake build Solution Challenge
lake env leanchecker Solution
lake env leanchecker-paranoid Solution
```

Challenge and Solution are distinct module environments. Three intentional challenge placeholders are excluded from the count of proof gaps. The solution uses only propext, Classical.choice and Quot.sound. Run the full Palomar workflow for its own verification. Compile the note twice with pdflatex.

## Provenance and review

The files in BasicResults and ContMeasurements are unchanged from [Mario Ullrich's Lean-ContMeasurements](https://github.com/mario-ullrich/Lean-ContMeasurements/tree/d56282b3a994a2564cb509203e277fba822cfd89) under Apache-2.0. His [prior Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000012) concerns different claims. The challenge reproduces the relevant model. The new proof is in Solution.lean. See formalization.yaml for authorship and automation.

The maintainer directed the research and authorized publication. OpenAI ChatGPT and Codex developed the mathematical argument, Lean extension, manuscript and checks. Earlier symbolic search experiments motivated the question. No independent human review or endorsement is claimed.
