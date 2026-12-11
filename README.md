# Rook-graph counterexamples for distance mutual-visibility coloring

The domination-number strengthening of the Cartesian-product bound
posed by Babu, Brešar, Lakshmanan and Samadi fails. The concrete
counterexample is the product of an edge and the 7-by-7 rook graph,
which admits a six-color assignment although the proposed lower
bound is seven. The prime-indexed family gives an unbounded gap.
[Source question, Section 8](https://arxiv.org/html/2510.10284v1#S8)

## Reproduce

- [Research note](rook-product-visibility.pdf) and [LaTeX source](rook-product-visibility.tex)
- [Arithmetic and coloring lemma](PrimeColoring.lean)
- [Graph model and main theorems](RookProductVisibility.lean)
- [Independent check of the 98-vertex example](verify.py)

```sh
lake build
python verify.py
```

The pinned Lean 4.19.0 toolchain uses its standard library. The build
checks `RookVisibility.counterexample_98`,
`RookVisibility.prime_family`, and `RookVisibility.unbounded_gap`,
and prints their axiom dependencies. The Python checker needs only
Python's standard library.
