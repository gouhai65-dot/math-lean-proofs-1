# Verification on 2 January 2027

The [baseline](BASELINE.md) identifies the release and the [named declarations](lean.json). The [original coverage guide](../FORMALIZATION.md) maps the mathematical statements to their assumptions. This audit uses a separate scale.

|Grade|Scope|
|---|---|
|L0|Written proof only|
|L1|A computation or auxiliary lemma|
|L2|Substantial proof steps with a remaining bridge|
|L3|The specified theorem under the assumptions in its signature|
|L4|End-to-end verification, including the necessary mathematics|

A grade applies to a named assertion. A complete proof of an auxiliary statement need not give L3 for the theorem using it. An axiom report also cannot distinguish an assumption passed as an argument from a hypothesis intended for a corollary.

## Reproduction

Run the [verification commands](../docs/reproduce.md) and the [optional numerical replay](../scripts/liouvillian/README.md) separately. In Lean 4.37.1 the nine pinned dependencies were checked and the local library was rebuilt without its own compiled outputs. The [checker](../scripts/check_lean.py) compares the declaration list with the audit file, checks source restrictions and obtains the axioms. The only axioms reported across 2,146 declarations were propext, Classical.choice and Quot.sound. See the baseline for counts. The main library takes the numerical inequality as an explicit hypothesis wherever required.

In the separate Lean 4.34.1 environment the audit was run against the available compiled split library. The 1,654 upstream source digests and the local source conversions were checked. The report agreed with the [recorded axiom sets](../scripts/liouvillian/replay.json) for 804 local declarations, 33 connecting declarations and the imported numerical theorem. The [connecting term](../scripts/liouvillian/Unconditional.lean) checks the numerical statement directly. This run reused compiled dependencies. It did not rebuild the entire original upstream import graph or perform a second kernel implementation check.

For the elliptic application the external combined theorem was located in source. Its additional import closure was not compiled in this replay. The project's conditional interface and the paper's analytic deductions must still be read with their stated hypotheses. No blanket L4 classification follows from either run.
