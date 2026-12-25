# Reproducing the forest experiments

Companion to *A Tight 4/3-Approximation for Minimum-Cost Forests with Downward-Monotone Demands*, by Runtao Xie, Section 8. This package is separate from the pdfLaTeX source archive. There are no input data files and no proof-assistant dependencies.

The revised checks ran on CPython 3.12.16 with NetworkX 3.7. In a separate environment, from the extracted directory, run the commands below. Assertions must be enabled. The first command installs the only third-party dependency. No network access is needed to run the checks after installation.

    python -m pip install -r requirements.txt
    python verify43.py
    python witness_audit.py
    python verify_tight43.py
    python all_predicates.py 4
    python cut_audit.py

The optional argument 4 sets the worker count for all_predicates.py. Omit it for one worker. The logs directory holds the expected standard output. Forest costs and inequalities are evaluated exactly. Ratios in the eight-vertex log use nine decimal places.

| Script | Output | Scope |
|---|---|---|
| verify43.py | small-instances.log | 11,529 four-vertex cardinality instances, 3,000 generated graphs, 1,000 weighted packings |
| witness_audit.py | witness-log.log | 5,000 comparison forests, pointwise tree inequalities, matching objective |
| verify_tight43.py | eight-vertices.log | Five parameters, 50 label/order trials each, exact optimum and extended claims |
| all_predicates.py | four-vertex.log | 4,096 edge-state vectors and 166 admissible predicates, all comparison forests |
| cut_audit.py | cut-audit.log | Two fixed five-vertex graphs, 7,579 predicates per graph, direct cut feasibility and independent objective calculations |

The four-vertex cardinality cases overlap with the exhaustive four-vertex suite. The cut audit enumerates all admissible families on only the two specified graphs. It reads the solver's chosen interval order when reconstructing the matching optimum. It derives all partitions separately from the cuts, optimizes the matching objective by enumeration and the packing objective by a forward dynamic program. No finite test proves the universal bound.

The implementation in forest43.py takes vertices 0 through n-1 and edge triples (u, v, integer_cost). Nonnegative rational costs must be scaled to integers by a common denominator. Divide reported costs and bounds by that denominator. Use solve(n, edges, k) for a cardinality threshold or solve(n, edges, big=predicate) for a function on nonempty frozensets that returns true for a feasible component. The caller supplies an upward-closed predicate. The solver reports infeasible graphs by raising ValueError. The implementation prioritizes readability. Several verification procedures have exponential complexity and are intended only for small inputs.

The implementation and four original test scripts are unchanged. Codex added cut_audit.py for this revision.
