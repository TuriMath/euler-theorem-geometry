import Mathlib

/-!
# Euler's theorem in geometry: statement B (Gauss, blind to A)

Source (TuriMath/euler-theorem-geometry#1, Wikipedia "Euler's theorem in geometry"):
> the distance *d* between the circumcenter and incenter of a triangle is given by d² = R(R − 2r) …
> where R and r denote the circumradius and inradius respectively (the radii of the circumscribed
> circle and inscribed circle respectively). … From the theorem follows the Euler inequality:
> R ≥ 2r, which holds with equality only in the equilateral case.

Scope (Hilbert, on the issue): part (1) d² = R(R − 2r); part (2) R ≥ 2r, with equality iff the
triangle is equilateral. The reciprocal form is not part of the statement.

This phrasing is deliberately elementary: it works in the coordinate plane `ℝ²` and does not use
Mathlib's `circumcenter` / `incenter` / `inradius`. The two circles are described by what they are.

Mapping, one line per piece of the source:
* "a triangle"                       ↦ points `A B C : ℝ²` with `¬ Collinear ℝ {A, B, C}`
* "circumscribed circle", "R"        ↦ centre `O`, radius `R`, with `dist O A = R`, `dist O B = R`,
                                       `dist O C = R` (in the plane this pins down `O` and `R`)
* "inscribed circle", "r"            ↦ centre `I` strictly inside the triangle (positive barycentric
                                       weights `a b c`, summing to 1), radius `r`, and the circle is
                                       tangent to each side line: `TangentToLine I r` for the lines
                                       `BC`, `CA`, `AB` (the least distance from `I` to the line is
                                       `r`, and it is attained)
* "circumcenter", "incenter"         ↦ `O`, `I`
* "the distance d between them"      ↦ `dist O I`
* "d² = R(R − 2r)"                   ↦ `dist O I ^ 2 = R * (R - 2 * r)`
* "Euler inequality R ≥ 2r"          ↦ `2 * r ≤ R`
* "equality only in the equilateral case" (scoped as iff)
                                     ↦ `R = 2 * r ↔ (dist A B = dist B C ∧ dist B C = dist C A)`
-/

namespace TuriMath.EulerTheoremGeometry.B

/-- The Euclidean plane `ℝ²`. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The circle with centre `I` and radius `r` is tangent to the line through `P` and `Q`:
every point `P + t • (Q - P)` of the line is at distance at least `r` from `I`, and some point
of the line is at distance exactly `r`. -/
def TangentToLine (I : Pt) (r : ℝ) (P Q : Pt) : Prop :=
  (∃ t : ℝ, dist I (P + t • (Q - P)) = r) ∧ ∀ t : ℝ, r ≤ dist I (P + t • (Q - P))

/-- `I` lies strictly inside triangle `ABC`. -/
def StrictlyInside (I A B C : Pt) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ I = a • A + b • B + c • C

/-- Euler's theorem in geometry, with the Euler inequality and its equality case. -/
def Statement : Prop :=
  ∀ (A B C O I : Pt) (R r : ℝ),
    ¬ Collinear ℝ ({A, B, C} : Set Pt) →
    -- circumscribed circle: centre O, radius R
    dist O A = R → dist O B = R → dist O C = R →
    -- inscribed circle: centre I inside the triangle, radius r, tangent to all three sides
    StrictlyInside I A B C →
    TangentToLine I r B C → TangentToLine I r C A → TangentToLine I r A B →
    dist O I ^ 2 = R * (R - 2 * r) ∧ 2 * r ≤ R ∧
      (R = 2 * r ↔ (dist A B = dist B C ∧ dist B C = dist C A))

/-! ## Sanity section: the hypotheses can all hold at once

The 3-4-5 right triangle `A = (0,0)`, `B = (4,0)`, `C = (0,3)`.
Circumcentre `O = (2, 3/2)` (midpoint of the hypotenuse), `R = 5/2`.
Incentre `I = (1,1)` with weights `5/12, 3/12, 4/12` (side lengths opposite, over the perimeter),
`r = 1`. Then `d² = 1 + 1/4 = 5/4 = (5/2)(5/2 − 2)`, as the theorem says. -/

section Sanity

private lemma dist_eq_sqrt (x y : Pt) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma tangent_of (I P Q : Pt) (t₀ : ℝ)
    (h₀ : (I 0 - (P + t₀ • (Q - P)) 0) ^ 2 + (I 1 - (P + t₀ • (Q - P)) 1) ^ 2 = 1)
    (h : ∀ t : ℝ, 1 ≤ (I 0 - (P + t • (Q - P)) 0) ^ 2 + (I 1 - (P + t • (Q - P)) 1) ^ 2) :
    TangentToLine I 1 P Q := by
  refine ⟨⟨t₀, ?_⟩, fun t => ?_⟩
  · rw [dist_eq_sqrt, h₀, Real.sqrt_one]
  · rw [dist_eq_sqrt]
    exact Real.one_le_sqrt.mpr (h t)

example : ¬ Collinear ℝ ({!₂[0, 0], !₂[4, 0], !₂[0, 3]} : Set Pt) := by
  rw [collinear_iff_of_mem (p₀ := !₂[0, 0]) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨s, hs⟩ := hv !₂[4, 0] (by simp)
  obtain ⟨u, hu⟩ := hv !₂[0, 3] (by simp)
  have h1 := congrFun (congrArg (⇑) hs) 0
  have h2 := congrFun (congrArg (⇑) hs) 1
  have h3 := congrFun (congrArg (⇑) hu) 0
  have h4 := congrFun (congrArg (⇑) hu) 1
  simp at h1 h2 h3 h4
  -- 4 = s v₀, 0 = s v₁, 0 = u v₀, 3 = u v₁
  have hs0 : s ≠ 0 := by rintro rfl; simp at h1
  have hv1 : v 1 = 0 := h2.resolve_left hs0
  rw [hv1, mul_zero] at h4
  norm_num at h4

example : dist (!₂[2, 3/2] : Pt) !₂[0, 0] = 5/2 ∧ dist (!₂[2, 3/2] : Pt) !₂[4, 0] = 5/2 ∧
    dist (!₂[2, 3/2] : Pt) !₂[0, 3] = 5/2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [dist_eq_sqrt] <;> simp <;> norm_num

example : StrictlyInside !₂[1, 1] !₂[0, 0] !₂[4, 0] !₂[0, 3] := by
  refine ⟨5/12, 3/12, 4/12, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i <;> simp <;> norm_num

-- side BC: B + t(C − B) = (4 − 4t, 3t); squared distance to I is 25(t − 3/5)² + 1
example : TangentToLine !₂[1, 1] 1 !₂[4, 0] !₂[0, 3] := by
  refine tangent_of _ _ _ (3/5) (by norm_num) (fun t => ?_)
  simp; nlinarith [sq_nonneg (t - 3/5)]

-- side CA: C + t(A − C) = (0, 3 − 3t); squared distance is 1 + (3t − 2)²
example : TangentToLine !₂[1, 1] 1 !₂[0, 3] !₂[0, 0] := by
  refine tangent_of _ _ _ (2/3) (by norm_num) (fun t => ?_)
  simp; nlinarith [sq_nonneg (3 * t - 2)]

-- side AB: A + t(B − A) = (4t, 0); squared distance is (1 − 4t)² + 1
example : TangentToLine !₂[1, 1] 1 !₂[0, 0] !₂[4, 0] := by
  refine tangent_of _ _ _ (1/4) (by norm_num) (fun t => ?_)
  simp; nlinarith [sq_nonneg (1 - 4 * t)]

end Sanity

/-! ## Concrete checks of the conclusions -/

-- 3-4-5 triangle: O = (2, 3/2), I = (1, 1), R = 5/2, r = 1: d² = 5/4 = R(R − 2r), and R > 2r
-- (not equilateral).
example : ((2 : ℚ) - 1) ^ 2 + (3/2 - 1) ^ 2 = 5/2 * (5/2 - 2 * 1) ∧ 2 * 1 < (5/2 : ℚ) := by
  norm_num

-- 5-12-13 triangle (right angle at the origin): O = (6, 5/2), R = 13/2, I = (2, 2), r = 2:
-- d² = 16 + 1/4 = 65/4 = (13/2)(13/2 − 4).
example : ((6 : ℚ) - 2) ^ 2 + (5/2 - 2) ^ 2 = 13/2 * (13/2 - 2 * 2) := by norm_num

-- Equilateral triangle of side s: R = s/√3, r = s/(2√3), so R = 2r and d = 0.
example (s : ℝ) : s / √3 = 2 * (s / (2 * √3)) := by
  have : √3 ≠ 0 := by positivity
  field_simp

end TuriMath.EulerTheoremGeometry.B
