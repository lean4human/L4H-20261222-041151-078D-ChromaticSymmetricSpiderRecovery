# Recovering a star from its coloring profiles

A connected graph with the same chromatic symmetric function as a finite star is isomorphic to that star. The Lean statement compares the sizes of the fibers of each proper coloring, as in the frozen target. [Frozen target](https://github.com/lean4human/L4H-20261222-041151-078D-ChromaticSymmetricSpiderRecovery/blob/29ae05c29f28bfe02793ebcd22195a140018d101/lean/targets/proposition/Target.lean)

Color the center zero and the leaves one. The matching coloring profile in the other graph has a unique vertex of color zero. Every other vertex has a neighbor by connectedness and that neighbor must be the zero-colored vertex. The two graphs have the same order because the color fibers partition the vertices. The corresponding stars are isomorphic by a relabeling of their centers.

This covers the case when every leg has length one. Martin, Morin and Wagner recover general spiders by reconstructing the subtree polynomial and determining the leg lengths. The reconstruction for arbitrary leg lengths remains open in this Lean work. [Martin, Morin and Wagner, Section 3](https://arxiv.org/pdf/math/0609339v3#page=11)

## Replay

Copy the admitted target to a scratch directory as `Target.lean` and copy `StarRecovery.lean` into the same directory. Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean
lean --trust=0 -DwarningAsError=true StarRecovery.lean
```

The final axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The original formalization and explanation are offered under CC BY 4.0.
