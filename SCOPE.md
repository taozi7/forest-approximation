# Proof map

This note separates graph statements, conditional statements about the comparison data, and finite tests. All cost arithmetic in Lean uses nonnegative integers. The paper's common-denominator scaling motivates these units. Neither the scaling algorithm nor its bit complexity is part of the Lean development.

## General graph facts

[Components.lean](Forest/Components.lean) models an undirected graph as an edge list. A side is a predicate on vertices. A component through a vertex is the intersection of the closed sides containing it. The predicate `Upward` expresses that adding vertices preserves largeness.

* `cuts_iff` proves the equivalence between feasibility on nonempty closed cuts and largeness of every component.
* `needed_iff` equates the small-cut insertion rule with joining distinct components when at least one is small.
* `closed_scan` proves that after any prefix of the scan, a small side is closed exactly when it is closed under all purchased and processed edges. `scan_feasible` gives feasibility.
* `unmarked` and `combine_marks` prove the descending-rank and common-order arguments. `lifetime` proves the initial-interval property up to a feasible final layer.

The general graph results are separate lemmas. The construction of all numerical data below from these graph definitions is not yet formalized.

## General bound

The main entry point is `Forest.four_thirds` in [Comparison.lean](Forest/Comparison.lean). A comparison forest is represented at this interface by a list of tree records. Its cost is the sum of the recorded tree costs. The output and certificate costs are parameters. All hypotheses are visible in the types.

| Interface | Inputs still requiring a graph or algorithm argument | Checked deductions |
|---|---|---|
| [Profile and Rows](Forest/Profiles.lean) | Prices $a\ge b$ bound the remaining prices. Counts satisfy $m(t)\le\ell(t)\le q(t)$ and are nonincreasing. | The integrals of $q$ through $a$ and $b$, the suffix cost identity, and the bound on each tree's baseline. |
| [Rows.Chains](Forest/Profiles.lean) | When two small components remain at $b$, the chosen edge covers a visit at each earlier layer and all remaining visits thereafter. | Choosing a single edge or nothing gives a matching bill of at most $C_T+b_T$. |
| [TwoLayer, OneLayer and Marks](Forest/Witness.lean) | The local merger counts, survivor positions, marked endpoint rules and coverage after the relevant threshold. | The pointwise inequalities for uncredited representatives, all three cases of the witness calculation, and the resulting profit lower bound. |
| [Tree.Offered and Separated](Forest/Comparison.lean) | The comparison trees have disjoint vertex sets. Each positive witness can be realized by an allowed bid of at least that profit on one to three vertices of the tree. | A simultaneous feasible packing exists. Dropping zero gains preserves the lower bound. |
| [Certificate](Forest/Comparison.lean) | The matching certificate is no larger than the sum of the comparison bills. Completion respects both certificates. The packing returns at least half the weight of every feasible packing, and the packing certificate equals the baseline minus the returned profit. | Both branch bounds, $3\min(M,P)\le U_M+2U_P\le 4C$, the lower certificate, and the special cases $C=0$, $D=0$ and $2D=C$. |

In particular, `Certificate` does not contain the final $4/3$ bound. [Example.lean](Forest/Example.lean) constructs a certificate for the three-vertex equal-cost path data for each positive integer edge cost.

An end-to-end proof of the general approximation theorem would still require constructing these inputs for every graph and comparison forest. This includes the general layer-count bound from tree deletion, representative tracking through contractions, the matching gadget and optimization argument, the implementation of completion accounting, and the half-profit proof for the four-set local search in Appendix A. The Lean code neither verifies the Python program nor proves its running time.

## Eight-vertex family

[Eight.lean](Forest/Eight.lean) uses ten edge bits and eight vertex bits. Feasibility quantifies over **all** nonempty cuts of size at most three. `unique_optimum` derives the optimum directly from those cuts. The affine cost expression is checked against the sum over the ordered edge list in [Sharp.lean](Forest/Sharp.lean).

The lower-bound proof works for a relaxation of the two purchase rules. This avoids assumptions about tie breaking, solver quality or the labels of representatives.

* [Threshold.lean](Forest/Threshold.lean) requires every purchased matching edge to have two small endpoint components of combined size at least four at a common threshold. It even allows a component to be counted twice. An outer vertex in a small component must be isolated. Thus none of the three outer edges can qualify.
* [Credits.lean](Forest/Credits.lean) allows at most three credited vertices per layer, each belonging to a small original component. A small augmented component must retain an unclaimed vertex. This permits the support to change between layers, and the purchase can contain any number of edges. `cut_count` uses the nine proper intervals of the outer path. `credit_bound` proves total credit at most $9+jL$ when $j$ edges cost at least $L$. The cost of a purchase containing an outer edge is at least $10+jL$, so it cannot be profitable.
* [Sharp.lean](Forest/Sharp.lean) implements completion by scanning the ten edges using the small-cut rule. Every initial subset of the seven non-outer edges forces the same result. Both purchase conditions are inhabited. `eight_vertex` combines exact optimality with the two completion costs. `sharp_for_all_choices` quantifies over every pair of purchases satisfying these necessary conditions.

The bridge from the manuscript's selection rules to these relaxed conditions is by inspection of the marking and eligibility definitions. There is no Lean implementation of the two optimization solvers here. The proof handles the three-representative restriction with arbitrarily many purchased edges. The separate claim in Corollary 7.2 with unlimited representatives and at most two purchased edges is tested in Python and is outside the Lean proof.

## Reproduction

Run the three Lean commands in the [README](README.md) from a clean checkout. The axiom audit counts theorem declarations including generated helpers. The kernel replay counts safe declarations including definitions and inductive types. These counts describe different things. Compiler-generated unsafe or partial internals are omitted by replay, and a non-internal unsafe or partial declaration causes a failure.

The independent [Python checks](checks/README.md) use CPython 3.12.16 and NetworkX 3.7. The four-vertex cardinality tests overlap with the larger four-vertex enumeration. The finite checks are evidence about implementations on those inputs only.
