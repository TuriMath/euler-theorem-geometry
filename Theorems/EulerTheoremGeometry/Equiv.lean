import Theorems.EulerTheoremGeometry.A
import Theorems.EulerTheoremGeometry.B

open Affine EuclideanGeometry

namespace TuriMath.EulerTheoremGeometry

section General

variable {V P : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Tangency of the circle `(x, r)` to the line through `p, q`, phrased in a general torsor. -/
def Tg (x : P) (r : ℝ) (p q : P) : Prop :=
  (∃ s : ℝ, dist x (AffineMap.lineMap p q s) = r) ∧ ∀ s : ℝ, r ≤ dist x (AffineMap.lineMap p q s)

lemma tg_iff_infDist (x : P) (r : ℝ) (p q : P) :
    Tg x r p q ↔ r = Metric.infDist x (line[ℝ, p, q] : Set P) := by
  have hne : (line[ℝ, p, q] : Set P).Nonempty := ⟨p, left_mem_affineSpan_pair ℝ p q⟩
  have hmem : ∀ s : ℝ, AffineMap.lineMap p q s ∈ (line[ℝ, p, q] : Set P) :=
    fun s => AffineMap.lineMap_mem_affineSpan_pair s p q
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    apply le_antisymm
    · refine (Metric.le_infDist hne).2 ?_
      intro y hy
      obtain ⟨u, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hy
      exact h u
    · rw [← hs]; exact Metric.infDist_le_dist_of_mem (hmem s)
  · intro h
    have hn : Nonempty (line[ℝ, p, q]) := ⟨⟨p, left_mem_affineSpan_pair ℝ p q⟩⟩
    have hd := dist_orthogonalProjection_eq_infDist (line[ℝ, p, q]) x
    have hmq := (orthogonalProjection (line[ℝ, p, q]) x).2
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmq
    have hd' : dist x (AffineMap.lineMap p q s) = Metric.infDist x (line[ℝ, p, q] : Set P) := by
      rw [hs]; exact hd
    refine ⟨⟨s, by rw [hd', h]⟩, fun u => ?_⟩
    rw [h]; exact Metric.infDist_le_dist_of_mem (hmem u)

lemma tg_iff_abs_signedInfDist (t : Triangle ℝ P) (i j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i)
    (hjk : j ≠ k) {x : P} (hx : x ∈ affineSpan ℝ (Set.range t.points)) (r : ℝ) :
    Tg x r (t.points j) (t.points k) ↔ r = |t.signedInfDist i x| := by
  rw [tg_iff_infDist, Simplex.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i hx]
  have hset : Set.range (t.faceOpposite i).points = {t.points j, t.points k} := by
    rw [Simplex.range_faceOpposite_points]
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have : m = j ∨ m = k := by omega
      tauto
    · rintro (rfl | rfl) <;> [exact ⟨j, hj, rfl⟩; exact ⟨k, hk, rfl⟩]
  have hn : Nonempty (affineSpan ℝ (Set.range (t.faceOpposite i).points)) :=
    ⟨⟨_, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩⟩
  rw [Simplex.orthogonalProjectionSpan, dist_orthogonalProjection_eq_infDist, hset]

lemma equilateral_iff (t : Triangle ℝ P) :
    t.Equilateral ↔ (dist (t.points 0) (t.points 1) = dist (t.points 1) (t.points 2) ∧
      dist (t.points 1) (t.points 2) = dist (t.points 2) (t.points 0)) := by
  constructor
  · intro h
    exact ⟨h.dist_eq (by decide) (by decide), h.dist_eq (by decide) (by decide)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨dist (t.points 0) (t.points 1), fun i j hij => ?_⟩
    have c01 := dist_comm (t.points 0) (t.points 1)
    have c12 := dist_comm (t.points 1) (t.points 2)
    have c02 := dist_comm (t.points 0) (t.points 2)
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

end General

section ToB

open TuriMath.EulerTheoremGeometry.B (Pt)

lemma tg_B (I : Pt) (r : ℝ) (P Q : Pt) :
    B.TangentToLine I r P Q ↔ Tg I r P Q := by
  have : ∀ s : ℝ, AffineMap.lineMap P Q s = P + s • (Q - P) := by
    intro s; rw [AffineMap.lineMap_apply]; simp [add_comm]
  simp only [B.TangentToLine, Tg, this]


lemma A_to_B (hA : A.Statement) : B.Statement := by
  intro A' B' C' O I R r hnc hOA hOB hOC hI hBC hCA hAB
  set t : Triangle ℝ Pt := ⟨![A', B', C'], affineIndependent_iff_not_collinear_set.2 hnc⟩ with ht
  have hpts : t.points = ![A', B', C'] := rfl
  have htop : affineSpan ℝ (Set.range t.points) = ⊤ := by
    rw [t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have hmem : ∀ x : Pt, x ∈ affineSpan ℝ (Set.range t.points) := by
    intro x; rw [htop]; trivial
  have hO : ∀ i, dist (t.points i) O = R := by
    intro i; fin_cases i
    · simpa [hpts, dist_comm] using hOA
    · simpa [hpts, dist_comm] using hOB
    · simpa [hpts, dist_comm] using hOC
  have hOc : O = t.circumcenter := Simplex.eq_circumcenter_of_dist_eq t (hmem O) hO
  have hRc : R = t.circumradius := Simplex.eq_circumradius_of_dist_eq t (hmem O) hO
  -- the incenter
  obtain ⟨a, b, c, ha, hb, hc, habc, hIe⟩ := hI
  have hw : ∑ i, (![a, b, c] : Fin 3 → ℝ) i = 1 := by simp [Fin.sum_univ_three, habc]
  have hIc : I = Finset.univ.affineCombination ℝ t.points ![a, b, c] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp [Fin.sum_univ_three, hpts, hIe]
  have hs : ∀ i, t.signedInfDist i I = r := by
    intro i
    have hpos : 0 < t.signedInfDist i I := by
      rw [hIc, Simplex.signedInfDist_affineCombination (i := i) t hw]
      refine mul_pos ?_ ?_
      · fin_cases i <;> simpa
      · rw [← dist_eq_norm_vsub]
        exact t.height_pos i
    have htg : ∀ j k, j ≠ i → k ≠ i → j ≠ k → Tg I r (t.points j) (t.points k) → 
        t.signedInfDist i I = r := by
      intro j k hj hk hjk h
      rw [tg_iff_abs_signedInfDist t i j k hj hk hjk (hmem I), abs_of_pos hpos] at h
      exact h.symm
    have h1 := (tg_B I r B' C').1 hBC
    have h2 := (tg_B I r C' A').1 hCA
    have h3 := (tg_B I r A' B').1 hAB
    fin_cases i
    · exact htg 1 2 (by decide) (by decide) (by decide) h1
    · exact htg 2 0 (by decide) (by decide) (by decide) h2
    · exact htg 0 1 (by decide) (by decide) (by decide) h3
  have hIinc : I = t.incenter :=
    (t.exists_forall_signedInfDist_eq_iff_eq_incenter (hmem I)).1 ⟨r, hs⟩
  have hr : r = t.inradius := by
    rw [← t.signedInfDist_incenter 0, ← hIinc, hs 0]
  have := hA Pt Pt t
  rw [← hOc, ← hIinc, ← hRc, ← hr] at this
  rw [equilateral_iff] at this
  simpa [hpts, dist_comm] using this

end ToB

section ToA

variable {V P : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

lemma tg_map {P₁ P₂ V₁ V₂ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace P₁]
    [NormedAddTorsor V₁ P₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
    [NormedAddTorsor V₂ P₂] (ψ : P₁ ≃ᵃⁱ[ℝ] P₂) (x : P₁) (r : ℝ) (p q : P₁) :
    Tg (ψ x) r (ψ p) (ψ q) ↔ Tg x r p q := by
  have h : ∀ s : ℝ, AffineMap.lineMap (ψ p) (ψ q) s = ψ (AffineMap.lineMap p q s) := by
    intro s
    exact (ψ.toAffineEquiv.toAffineMap.apply_lineMap p q s).symm
  simp only [Tg, h, AffineIsometryEquiv.dist_map]

lemma tg_sub (S : AffineSubspace ℝ P) [Nonempty S] (x : S) (r : ℝ) (p q : S) :
    Tg x r p q ↔ Tg (x : P) r (p : P) (q : P) := by
  have h : ∀ s : ℝ, ((AffineMap.lineMap p q s : S) : P) = AffineMap.lineMap (p : P) (q : P) s := by
    intro s
    simp [AffineMap.lineMap_apply]
  simp only [Tg, ← h]
  rfl


lemma B_to_A (hB : B.Statement) : A.Statement := by
  intro V P _ _ _ _ t
  set S : AffineSubspace ℝ P := affineSpan ℝ (Set.range t.points) with hS
  have hmem : ∀ i, t.points i ∈ S := fun i => subset_affineSpan ℝ _ ⟨i, rfl⟩
  have : Nonempty S := ⟨⟨t.points 0, hmem 0⟩⟩
  have hfin : Module.finrank ℝ S.direction = 2 := by
    rw [hS, direction_affineSpan]
    exact t.independent.finrank_vectorSpan (by simp)
  have : FiniteDimensional ℝ S.direction := Module.finite_of_finrank_pos (by omega)
  let φ : S.direction ≃ₗᵢ[ℝ] B.Pt :=
    ((stdOrthonormalBasis ℝ S.direction).reindex (finCongr hfin)).repr
  let p0 : S := ⟨t.points 0, hmem 0⟩
  let ψ : S ≃ᵃⁱ[ℝ] B.Pt :=
    (AffineIsometryEquiv.vaddConst ℝ p0).symm.trans φ.toAffineIsometryEquiv
  have hψ : ∀ x : S, ψ x = φ (x -ᵥ p0) := fun x => rfl
  have hψd : ∀ x y : S, dist (ψ x) (ψ y) = dist (x : P) (y : P) := fun x y => by
    rw [AffineIsometryEquiv.dist_map]; rfl
  let pS : Fin 3 → S := fun i => ⟨t.points i, hmem i⟩
  -- the triangle in the plane
  have hind : AffineIndependent ℝ (ψ ∘ pS) := by
    have h1 : AffineIndependent ℝ pS := by
      apply AffineIndependent.of_comp S.subtype
      exact t.independent
    exact h1.map' ψ.toAffineEquiv.toAffineMap ψ.injective
  have hpts : (![ψ (pS 0), ψ (pS 1), ψ (pS 2)] : Fin 3 → B.Pt) = ψ ∘ pS := by
    funext i; fin_cases i <;> rfl
  have hnc : ¬ Collinear ℝ ({ψ (pS 0), ψ (pS 1), ψ (pS 2)} : Set B.Pt) := by
    rw [← affineIndependent_iff_not_collinear_set, hpts]; exact hind
  -- the circumcircle and incircle
  have hOS : t.circumcenter ∈ S := Simplex.circumcenter_mem_affineSpan t
  have hIS : t.incenter ∈ S := t.incenter_mem_affineSpan_range
  let OS : S := ⟨_, hOS⟩
  let IS : S := ⟨_, hIS⟩
  have hdO : ∀ i, dist (ψ OS) (ψ (pS i)) = t.circumradius := fun i => by
    rw [hψd]; simpa [OS, pS, dist_comm] using t.dist_circumcenter_eq_circumradius i
  -- strictly inside
  have hin : B.StrictlyInside (ψ IS) (ψ (pS 0)) (ψ (pS 1)) (ψ (pS 2)) := by
    have hsum : ∑ i, t.excenterWeights ∅ i = 1 := by
      classical
      have := t.sum_excenterWeights ∅
      simpa [t.excenterExists_empty] using this
    have hIeq : t.incenter = Finset.univ.affineCombination ℝ t.points (t.excenterWeights ∅) :=
      t.incenter_eq_affineCombination
    have hV : t.incenter -ᵥ t.points 0 =
        ∑ i, t.excenterWeights ∅ i • (t.points i -ᵥ t.points 0) := by
      rw [hIeq, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum
        (t.points 0), vadd_vsub, Finset.weightedVSubOfPoint_apply]
    have hD : IS -ᵥ p0 = ∑ i, t.excenterWeights ∅ i • (pS i -ᵥ p0) := by
      apply Subtype.ext
      simpa [IS, p0, pS] using hV
    have hψI : ψ IS = ∑ i, t.excenterWeights ∅ i • ψ (pS i) := by
      rw [hψ, hD, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hψ]
    have h0 : ψ (pS 0) = 0 := by rw [hψ]; simp [pS, p0]
    refine ⟨t.excenterWeights ∅ 0, t.excenterWeights ∅ 1, t.excenterWeights ∅ 2,
      t.excenterWeights_empty_pos 0, t.excenterWeights_empty_pos 1,
      t.excenterWeights_empty_pos 2, ?_, ?_⟩
    · simpa [Fin.sum_univ_three] using hsum
    · rw [hψI]; simp [Fin.sum_univ_three]
  have hTg : ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
      B.TangentToLine (ψ IS) t.inradius (ψ (pS j)) (ψ (pS k)) := by
    intro i j k hj hk hjk
    rw [tg_B, tg_map, tg_sub]
    rw [tg_iff_abs_signedInfDist t i j k hj hk hjk hIS, t.signedInfDist_incenter,
      abs_of_pos t.inradius_pos]
  have key := hB _ _ _ (ψ OS) (ψ IS) t.circumradius t.inradius hnc (hdO 0) (hdO 1) (hdO 2) hin
    (hTg 0 1 2 (by decide) (by decide) (by decide))
    (hTg 1 2 0 (by decide) (by decide) (by decide))
    (hTg 2 0 1 (by decide) (by decide) (by decide))
  rw [hψd] at key
  simp only [hψd] at key
  rw [equilateral_iff]
  simpa [OS, IS, pS] using key

end ToA
/-- The two independent statements of Euler's theorem in geometry are equivalent. -/
theorem equiv : A.Statement ↔ B.Statement :=
  ⟨fun h => A_to_B h, fun h => B_to_A h⟩

end TuriMath.EulerTheoremGeometry
