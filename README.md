# Euler's theorem in geometry

For a triangle with circumcenter `O`, incenter `I`, circumradius `R` and inradius `r`, `|OI|² = R(R − 2r)`. It follows that `R ≥ 2r` (Euler's inequality), with equality if and only if the triangle is equilateral. The Lean statement is for a triangle in an arbitrary real inner product space torsor, using Mathlib's `Affine.Triangle`.

**Source:** Wikipedia, "Euler's theorem in geometry" (Euler 1765, earlier Chapple 1746); Johnson, *Advanced Euclidean Geometry*; Dunham, *Euler: The Master of Us All*.
**Status:** verified, Tier 3.

## What is checked

`Theorems/EulerTheoremGeometry/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

A direct algebraic proof in an inner product space, with no coordinates. The incenter weights are `r/hᵢ` (from Mathlib's definition). `hᵢ² d_{jk}²` is the Gram determinant at each vertex (via the altitude foot), and `4R²G = p²q²m²` comes from the circumcenter lying in the span; then `d² = R² − 2Rr` is a rational-function identity in the side lengths. For the equality case, `R = 2r` iff `O = I` iff the two linear equations on the incenter weights force `p = q = m`.

Main Mathlib lemmas: `Affine.Simplex.excenterWeights`, `Affine.Simplex.inradius_eq_abs_inv_sum`, `Affine.Simplex.incenter_eq_affineCombination`, `Affine.Simplex.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero`, `Affine.Simplex.dist_circumcenter_eq_circumradius`, `Affine.Simplex.circumradius_pos`, `Affine.Simplex.inradius_pos`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
