# Minimum-cost forests with downward-monotone demands

Lean 4 proofs and reproducible Python checks accompanying Runtao Xie's manuscript *A Tight 4/3-Approximation for Minimum-Cost Forests with Downward-Monotone Demands*.

[中文说明](README.zh-CN.md) · [Proof map and hypotheses](SCOPE.md) · [Numerical checks](checks/README.md)

**Scope.** This is a partial formalization. It includes graph lemmas, a general approximation theorem conditional on explicit comparison data, and a direct proof of the eight-vertex example for every integer $L\ge 40$. The general algorithm has not been verified end to end.

## Main results

* [Forest.four_thirds](Forest/Comparison.lean) proves the two branch inequalities and their combination. Write $C$ for the comparison cost and $D$ for the sum of the second-largest edge prices of the comparison trees. For matching cost $M$, packing cost $P$ and computed bounds $U_M,U_P$, it gives

  $$M\le C+D,\qquad 2P+D\le3C,\qquad 3\min(M,P)\le U_M+2U_P\le4C.$$

  The theorem takes a [comparison certificate](SCOPE.md#general-bound) as input. It proves the numerical bounds from those premises. Deriving that certificate from every execution of Algorithm 1 remains open in this formalization.

* [Forest.Eight.eight_vertex](Forest/Sharp.lean) proves uniqueness of the optimum, computes its cost, and evaluates the greedy completion for every pair of purchases satisfying the stated eligibility and positive-profit conditions. The two outputs both cost $4L+12$, while the optimum costs $3L+39$.
* [Forest.Eight.sharp_for_all_choices](Forest/Sharp.lean) proves that for every nonnegative rational $a/b<4/3$, the ratio is strictly above $a/b$ and below $4/3$ for all sufficiently large $L$. This establishes the obstruction for these choices of purchases and completion. It gives no hardness threshold for other algorithms.

## Run Lean

The toolchain is pinned to Lean 4.19.0. The library depends only on the standard distribution. With Lean and Lake available, run from the repository root in a clean checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of the project theorems and rejects any outside `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) rechecks safe project declarations in a fresh kernel environment starting from `Std`. It also checks that all Lean sources under `Forest/` are imported. The audit and replay are separate from the library.

The [audit log](verification/audit.txt) and [replay log](verification/replay.txt) record the results. The declaration counts include compiler-generated auxiliary declarations.

## Run the finite checks

From the repository root, using a separate Python 3.12 environment, run

```sh
python -m pip install -r checks/requirements.txt
python checks/verify43.py
python checks/witness_audit.py
python checks/verify_tight43.py
python checks/all_predicates.py 4
python checks/cut_audit.py
```

Keep assertions enabled. [checks/](checks/) contains the integer-cost solver, the five checks, expected outputs and checksums. These experiments are separate from the Lean proofs. The exhaustive four-vertex test covers 679,936 graph–predicate pairs. The five-vertex test uses all 7,579 admissible predicates on **two fixed graphs**.

## Provenance

The original manuscript and computational work used ChatGPT (OpenAI). Codex (OpenAI) assisted with review, the additional five-vertex cut audit, and the Lean formalization in this repository. The manuscript and author are identified for attribution. This repository contains verification materials only.
