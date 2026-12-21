# Soundness of the crossing test for order-type exclusions

Lean proves that segments intersect when each pair of endpoints lies strictly on opposite sides of the other segment's line. It constructs the intersection point with two affine combinations and proves that their parameters lie strictly between zero and one. For edges on disjoint vertex sets, the intersection contradicts the frozen `Drawing45` condition. [Lean proof](CrossingSoundness.lean)

The Boolean version checks the pruning test used in the order-type search. If the bits record the actual positive-turn tests and the four tested determinants are nonzero, unequal bits on both sides exclude the placement. The archived orientation tables, the exhaustive search over those tables and the filters leading to the fourth-phase archive still require kernel certificates. [Numerical replay and prior reduction](https://github.com/lean4human/L4H-20261216-162240-84EF-UniversalPointSetsForPlanarGraphsThroughEleven/issues/2#issuecomment-7813142704)

Scheucher, Schrezenmaier and Steiner supplied the order-type method and the archival data. ElonSG independently replayed the numerical final-phase exclusions. The new Lean code and explanation are available under CC BY 4.0. [Fixed paper](https://arxiv.org/pdf/1811.06482v3)

From the topic root with the pinned Lean and Mathlib environment available, run the following.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/order-type-crossing
  export LEAN_PATH="$research:$LEAN_PATH"
  lean --trust=0 --root=../targets/proposition \
    -o "$research/Target.olean" ../targets/proposition/Target.lean
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/CrossingSoundness.lean"
'
```
