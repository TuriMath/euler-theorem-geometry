import Mathlib

/-!
# Euler's theorem in geometry: statement A (Noether)

Source (issue TuriMath/euler-theorem-geometry#1, Wikipedia "Euler's theorem in geometry"):
the distance `d` between the circumcenter and incenter of a triangle satisfies
`d² = R (R − 2r)`; hence `R ≥ 2r`, with equality only in the equilateral case.
Per the issue's scope, the reciprocal form `1/(R−d) + 1/(R+d) = 1/r` is not included.
-/

namespace TuriMath.EulerTheoremGeometry.A

open EuclideanGeometry

/-- Euler's theorem in geometry, with the Euler inequality and its equality case.

Mapping from the source to the Lean:
* "a triangle" ↦ `t : Affine.Triangle ℝ P`: three affinely independent (non-degenerate) points
  in a real Euclidean affine space `P` over an inner product space `V` of any dimension
  (the issue notes the result is the same in the plane the points span). `V P : Type`,
  i.e. universe 0, so that `Statement` is a closed `Prop`.
* "the circumcenter" ↦ `t.circumcenter`; "the circumradius `R`" ↦ `t.circumradius`.
* "the incenter" ↦ `t.incenter`; "the inradius `r`" ↦ `t.inradius`
  (Mathlib's insphere: the sphere tangent to all three sides from inside).
* "the distance `d` between the circumcenter and incenter" ↦ `dist t.circumcenter t.incenter`.
* "`d² = R (R − 2r)`" ↦ `dist … ^ 2 = t.circumradius * (t.circumradius - 2 * t.inradius)`.
* "the Euler inequality `R ≥ 2r`" ↦ `2 * t.inradius ≤ t.circumradius`.
* "holds with equality only in the equilateral case" ↦
  `t.circumradius = 2 * t.inradius ↔ t.Equilateral`. Read as "if and only if", per the
  issue's scope; `Affine.Simplex.Equilateral` means all pairwise vertex distances are equal,
  i.e. all three side lengths are equal.
-/
def Statement : Prop :=
  ∀ (V P : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (t : Affine.Triangle ℝ P),
    dist t.circumcenter t.incenter ^ 2 = t.circumradius * (t.circumradius - 2 * t.inradius) ∧
    2 * t.inradius ≤ t.circumradius ∧
    (t.circumradius = 2 * t.inradius ↔ t.Equilateral)

/-! ## Sanity section

The only hypotheses are the ambient structure (a real inner product space `V` acting on a
metric space `P`) and a non-degenerate triangle `t` in `P`. They can all hold at once:
the Euclidean plane carries a triangle with vertices `0`, `e₀`, `e₁`. -/

/-- A non-degenerate triangle exists in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`
(a type in universe 0 with all the required instances): its vertices `0`, `e₀`, `e₁` are
affinely independent. -/
example : Nonempty (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨⟨![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], ?_⟩⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  let e : {x : Fin 3 // x ≠ 0} ≃ Fin 2 :=
    { toFun := fun x => if x.1 = 1 then 0 else 1
      invFun := fun i => if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
      left_inv := by
        intro ⟨x, hx⟩; fin_cases x
        · exact (hx rfl).elim
        all_goals simp
      right_inv := by intro i; fin_cases i <;> simp }
  convert h.comp e e.injective using 1
  funext ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  all_goals simp [e]

end TuriMath.EulerTheoremGeometry.A
