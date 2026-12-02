import Theorems.EulerTheoremGeometry.A
import Theorems.EulerTheoremGeometry.Equiv

open Affine EuclideanGeometry

namespace TuriMath.EulerTheoremGeometry

section Core

/-- Pure real arithmetic behind Euler's formula. `p q m` are the side lengths, `h0 h1 h2` the
heights, `w0 w1 w2` the incenter weights, `R r` the radii. -/
lemma core_pre (p q m R r h0 h1 h2 w0 w1 w2 : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hR : 0 < R) (hr : 0 < r)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hw0 : w0 * h0 = r) (hw1 : w1 * h1 = r) (hw2 : w2 * h2 = r)
    (hsum : w0 + w1 + w2 = 1)
    (G : ℝ)
    (e0 : h0 ^ 2 * m ^ 2 = G) (e1 : h1 ^ 2 * q ^ 2 = G) (e2 : h2 ^ 2 * p ^ 2 = G)
    (hRG : 4 * R ^ 2 * G = p ^ 2 * q ^ 2 * m ^ 2) :
    ∃ s : ℝ, s = p + q + m ∧ w1 = q / s ∧ w2 = p / s ∧ w0 = m / s ∧ r * s = h0 * m ∧
      R * (2 * (h0 * m)) = p * q * m := by
  have hGpos : 0 < G := by rw [← e0]; positivity
  have sq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 = b ^ 2 → a = b :=
    fun a b ha hb h => (sq_eq_sq₀ ha hb).1 h
  have hg1 : h1 * q = h0 * m := sq _ _ (by positivity) (by positivity) (by rw [mul_pow, mul_pow, e1, e0])
  have hg2 : h2 * p = h0 * m := sq _ _ (by positivity) (by positivity) (by rw [mul_pow, mul_pow, e2, e0])
  set g := h0 * m with hg
  have hgpos : 0 < g := by positivity
  have hw0' : w0 * g = r * m := by rw [hg, ← hw0]; ring
  have hw1' : w1 * g = r * q := by rw [← hg1, ← hw1]; ring
  have hw2' : w2 * g = r * p := by rw [← hg2, ← hw2]; ring
  have hgs : g = r * (p + q + m) := by
    have : (w0 + w1 + w2) * g = r * (m + q + p) := by linarith
    rw [hsum] at this; linarith
  have hspos : 0 < p + q + m := by positivity
  refine ⟨p + q + m, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff hspos.ne']; apply mul_left_cancel₀ hr.ne'; linear_combination (-w1) * hgs + hw1'
  · rw [eq_div_iff hspos.ne']; apply mul_left_cancel₀ hr.ne'; linear_combination (-w2) * hgs + hw2'
  · rw [eq_div_iff hspos.ne']; apply mul_left_cancel₀ hr.ne'; linear_combination (-w0) * hgs + hw0'
  · linarith
  · have : (R * (2 * g)) ^ 2 = (p * q * m) ^ 2 := by
      have hg2' : g ^ 2 = G := by rw [← e0, hg]; ring
      linear_combination hRG + 4 * R ^ 2 * hg2'
    exact sq _ _ (by positivity) (by positivity) this


lemma core (p q m R r h0 h1 h2 w0 w1 w2 : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hR : 0 < R) (hr : 0 < r)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hw0 : w0 * h0 = r) (hw1 : w1 * h1 = r) (hw2 : w2 * h2 = r)
    (hsum : w0 + w1 + w2 = 1)
    (G : ℝ) (hG : G = p ^ 2 * q ^ 2 - ((p ^ 2 + q ^ 2 - m ^ 2) / 2) ^ 2)
    (e0 : h0 ^ 2 * m ^ 2 = G) (e1 : h1 ^ 2 * q ^ 2 = G) (e2 : h2 ^ 2 * p ^ 2 = G)
    (hRG : 4 * R ^ 2 * G = p ^ 2 * q ^ 2 * m ^ 2) :
    R ^ 2 - (w1 * p ^ 2 + w2 * q ^ 2) + w1 ^ 2 * p ^ 2
        + 2 * w1 * w2 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) + w2 ^ 2 * q ^ 2 = R ^ 2 - 2 * R * r ∧
      (w1 * p ^ 2 + w2 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) = p ^ 2 / 2 →
        w1 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) + w2 * q ^ 2 = q ^ 2 / 2 → q = m ∧ p = m) ∧
      (p = m → q = m → R = 2 * r) := by
  obtain ⟨s, hs, hw1v, hw2v, hw0v, hrs, hRg⟩ :=
    core_pre p q m R r h0 h1 h2 w0 w1 w2 hp hq hm hR hr hh0 hh1 hh2 hw0 hw1 hw2 hsum G e0 e1 e2 hRG
  have hspos : 0 < s := by rw [hs]; positivity
  have h2Rr : 2 * R * r * s = p * q * m := by linear_combination hRg + 2 * R * hrs
  refine ⟨?_, ?_, ?_⟩
  · have h : 2 * R * r = p * q * m / s := by rw [eq_div_iff hspos.ne']; exact h2Rr
    rw [h, hw1v, hw2v]
    field_simp
    rw [hs]
    ring
  · intro e1' e2'
    rw [hw1v, hw2v] at e1' e2'
    field_simp at e1' e2'
    rw [hs] at e1' e2'
    have b1 : (q - m) * (p + q + m) = 0 := by linear_combination e1'
    have b2 : (p - m) * (p + q + m) = 0 := by linear_combination e2'
    have hs' : p + q + m ≠ 0 := by positivity
    have c1 := (mul_eq_zero.1 b1).resolve_right hs'
    have c2 := (mul_eq_zero.1 b2).resolve_right hs'
    constructor <;> linarith
  · intro hpm hqm
    subst hpm hqm
    have hh : h0 = 3 * r := by
      have : r * (q + q + q) = h0 * q := by rw [← hs, hrs]
      have : q * (h0 - 3 * r) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hq.ne'
      linarith
    subst hh
    have h12 : 12 * r ^ 2 = q ^ 2 := by
      have : q ^ 2 * (12 * r ^ 2 - q ^ 2) = 0 := by linear_combination (4/3) * e0 + (4/3) * hG
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    have h6 : 6 * R * r = q ^ 2 := by
      have : q * (6 * R * r - q ^ 2) = 0 := by linear_combination hRg
      have := (mul_eq_zero.1 this).resolve_left hq.ne'
      linarith
    have : r * (6 * R - 12 * r) = 0 := by linear_combination h6 - h12
    have := (mul_eq_zero.1 this).resolve_left hr.ne'
    linarith

end Core

section Geometry

open scoped RealInnerProductSpace

variable {V P : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

lemma gram_aux (n e : V) (s : ℝ) (h : ⟪n, e⟫ = 0) :
    ‖n‖ ^ 2 * ‖e‖ ^ 2 =
      ‖n + s • e‖ ^ 2 * ‖n + (s - 1) • e‖ ^ 2 - ⟪n + s • e, n + (s - 1) • e⟫ ^ 2 := by
  have h' : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact h
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, h, h']
  simp only [RCLike.conj_to_real]
  ring

lemma height_sq (t : Triangle ℝ P) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (t.height i) ^ 2 * ‖t.points k -ᵥ t.points j‖ ^ 2 =
      ‖t.points i -ᵥ t.points j‖ ^ 2 * ‖t.points i -ᵥ t.points k‖ ^ 2 -
        ⟪t.points i -ᵥ t.points j, t.points i -ᵥ t.points k⟫ ^ 2 := by
  set F := t.altitudeFoot i with hF
  have hset : t.points '' {i}ᶜ = {t.points j, t.points k} := by
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have : m = j ∨ m = k := by omega
      tauto
    · rintro (rfl | rfl) <;> [exact ⟨j, fun h => hij h.symm, rfl⟩; exact ⟨k, fun h => hik h.symm, rfl⟩]
  have hFmem : F ∈ line[ℝ, t.points j, t.points k] := by
    have := t.altitudeFoot_mem_affineSpan_image_compl i
    rwa [hset] at this
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hFmem
  have hFv : F -ᵥ t.points j = s • (t.points k -ᵥ t.points j) := by
    rw [← hs, AffineMap.lineMap_vsub_left]
  have hj := t.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
  have hk := t.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik
  have hn : ⟪t.points i -ᵥ F, t.points k -ᵥ t.points j⟫ = 0 := by
    rw [← vsub_sub_vsub_cancel_right (t.points k) (t.points j) F, inner_sub_right, real_inner_comm,
      hk, real_inner_comm, hj, sub_zero]
  have h1 : t.points i -ᵥ t.points j = (t.points i -ᵥ F) + s • (t.points k -ᵥ t.points j) := by
    rw [← hFv, vsub_add_vsub_cancel]
  have h2 : t.points i -ᵥ t.points k =
      (t.points i -ᵥ F) + (s - 1) • (t.points k -ᵥ t.points j) := by
    have : F -ᵥ t.points k = (s - 1) • (t.points k -ᵥ t.points j) := by
      rw [← vsub_sub_vsub_cancel_right F (t.points k) (t.points j), hFv, sub_smul, one_smul]
    rw [← vsub_add_vsub_cancel (t.points i) F (t.points k), this]
  have hh : t.height i = ‖t.points i -ᵥ F‖ := by
    rw [Simplex.height, dist_eq_norm_vsub V]
  rw [h1, h2, hh]
  exact gram_aux _ _ s hn

lemma inner_eq_norm (a b : V) : ⟪a, b⟫ = (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]; ring

lemma height_sq' (t : Triangle ℝ P) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (t.height i) ^ 2 * dist (t.points j) (t.points k) ^ 2 =
      dist (t.points i) (t.points j) ^ 2 * dist (t.points i) (t.points k) ^ 2 -
        ((dist (t.points i) (t.points j) ^ 2 + dist (t.points i) (t.points k) ^ 2 -
          dist (t.points j) (t.points k) ^ 2) / 2) ^ 2 := by
  have h := height_sq t i j k hij hik hjk
  rw [inner_eq_norm, vsub_sub_vsub_cancel_left] at h
  simp only [← dist_eq_norm_vsub V] at h
  rw [dist_comm (t.points k) (t.points j)] at h
  exact h

lemma comb_vsub (t : Triangle ℝ P) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    (Finset.univ.affineCombination ℝ t.points w) -ᵥ t.points 0 =
      w 1 • (t.points 1 -ᵥ t.points 0) + w 2 • (t.points 2 -ᵥ t.points 0) := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw (t.points 0),
    vadd_vsub, Finset.weightedVSubOfPoint_apply]
  simp [Fin.sum_univ_three]

/-- Inner products of the circumcenter (relative to vertex 0) with the two edges at vertex 0. -/
lemma circ_inner (t : Triangle ℝ P) :
    ‖t.circumcenter -ᵥ t.points 0‖ ^ 2 = t.circumradius ^ 2 ∧
    ⟪t.circumcenter -ᵥ t.points 0, t.points 1 -ᵥ t.points 0⟫ =
      dist (t.points 0) (t.points 1) ^ 2 / 2 ∧
    ⟪t.circumcenter -ᵥ t.points 0, t.points 2 -ᵥ t.points 0⟫ =
      dist (t.points 0) (t.points 2) ^ 2 / 2 := by
  have hx : ‖t.circumcenter -ᵥ t.points 0‖ = t.circumradius := by
    rw [← dist_eq_norm_vsub V, dist_comm]; exact t.dist_circumcenter_eq_circumradius 0
  have key : ∀ j : Fin 3, ⟪t.circumcenter -ᵥ t.points 0, t.points j -ᵥ t.points 0⟫ =
      dist (t.points 0) (t.points j) ^ 2 / 2 := by
    intro j
    rw [inner_eq_norm, vsub_sub_vsub_cancel_right, hx, ← dist_eq_norm_vsub V,
      ← dist_eq_norm_vsub V, dist_comm t.circumcenter, dist_comm (t.points j) (t.points 0),
      t.dist_circumcenter_eq_circumradius j, dist_comm]
    ring
  exact ⟨by rw [hx], key 1, key 2⟩

lemma circ_formula (t : Triangle ℝ P) :
    4 * t.circumradius ^ 2 * (dist (t.points 0) (t.points 1) ^ 2 * dist (t.points 0) (t.points 2) ^ 2
      - ((dist (t.points 0) (t.points 1) ^ 2 + dist (t.points 0) (t.points 2) ^ 2
        - dist (t.points 1) (t.points 2) ^ 2) / 2) ^ 2) =
    dist (t.points 0) (t.points 1) ^ 2 * dist (t.points 0) (t.points 2) ^ 2 *
      dist (t.points 1) (t.points 2) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := circ_inner t
  obtain ⟨w, hw, hO⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    (Simplex.circumcenter_mem_affineSpan t)
  have hx := comb_vsub t w hw
  rw [← hO] at hx
  set x := t.circumcenter -ᵥ t.points 0
  set u := t.points 1 -ᵥ t.points 0
  set v := t.points 2 -ᵥ t.points 0
  have hu : ‖u‖ = dist (t.points 0) (t.points 1) := by
    rw [← dist_eq_norm_vsub V, dist_comm]
  have hv : ‖v‖ = dist (t.points 0) (t.points 2) := by
    rw [← dist_eq_norm_vsub V, dist_comm]
  have hm : ‖v - u‖ = dist (t.points 1) (t.points 2) := by
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V, dist_comm]
  have hc : ⟪u, v⟫ = ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2) / 2) := by
    rw [inner_eq_norm, ← norm_neg (u - v), neg_sub]
  rw [← hu, ← hv, ← hm, ← hc]
  rw [← hu] at h1
  rw [← hv] at h2
  have hx1 : ⟪x, u⟫ = w 1 * ‖u‖ ^ 2 + w 2 * ⟪u, v⟫ := by
    rw [hx]; simp [inner_add_left, inner_smul_left, real_inner_comm]
  have hx2 : ⟪x, v⟫ = w 1 * ⟪u, v⟫ + w 2 * ‖v‖ ^ 2 := by
    rw [hx]; simp [inner_add_left, inner_smul_left, real_inner_comm]
  have hxx : ‖x‖ ^ 2 = w 1 * ⟪x, u⟫ + w 2 * ⟪x, v⟫ := by
    calc ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
      _ = ⟪x, w 1 • u + w 2 • v⟫ := by rw [← hx]
      _ = _ := by rw [inner_add_right, inner_smul_right, inner_smul_right]
  rw [h0] at hxx
  rw [h1] at hxx hx1
  rw [h2] at hxx hx2
  have hm2 : ‖v - u‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫ := by linarith [hc]
  rw [hm2]
  generalize ‖u‖ ^ 2 = A at *
  generalize ‖v‖ ^ 2 = B at *
  generalize ⟪u, v⟫ = c at *
  generalize t.circumradius = R at *
  generalize ⟪x, u⟫ = X1 at *
  generalize ⟪x, v⟫ = X2 at *
  linear_combination (4 * (A * B - c ^ 2)) * hxx - (2 * A * B - 2 * B * c) * hx1
    - (2 * A * B - 2 * A * c) * hx2

lemma weight_mul_height (t : Triangle ℝ P) (i : Fin 3) :
    t.excenterWeights ∅ i * t.height i = t.inradius := by
  have hpos := t.sum_excenterWeightsUnnorm_empty_pos
  have hh := (t.height_pos i).ne'
  rw [Simplex.inradius_eq_abs_inv_sum, abs_of_pos (inv_pos.2 hpos)]
  simp only [Simplex.excenterWeights, Simplex.excenterWeightsUnnorm, Pi.smul_apply, smul_eq_mul]
  simp
  field_simp

lemma sum_weights (t : Triangle ℝ P) : ∑ i, t.excenterWeights ∅ i = 1 := by
  classical
  have := t.sum_excenterWeights ∅
  simpa [t.excenterExists_empty] using this

lemma incenter_vsub (t : Triangle ℝ P) :
    t.incenter -ᵥ t.points 0 = t.excenterWeights ∅ 1 • (t.points 1 -ᵥ t.points 0) +
      t.excenterWeights ∅ 2 • (t.points 2 -ᵥ t.points 0) := by
  rw [t.incenter_eq_affineCombination]
  exact comb_vsub t _ (sum_weights t)

lemma edge_facts (t : Triangle ℝ P) :
    ‖t.points 1 -ᵥ t.points 0‖ = dist (t.points 0) (t.points 1) ∧
    ‖t.points 2 -ᵥ t.points 0‖ = dist (t.points 0) (t.points 2) ∧
    ⟪t.points 1 -ᵥ t.points 0, t.points 2 -ᵥ t.points 0⟫ =
      (dist (t.points 0) (t.points 1) ^ 2 + dist (t.points 0) (t.points 2) ^ 2
        - dist (t.points 1) (t.points 2) ^ 2) / 2 := by
  have hu : ‖t.points 1 -ᵥ t.points 0‖ = dist (t.points 0) (t.points 1) := by
    rw [← dist_eq_norm_vsub V, dist_comm]
  have hv : ‖t.points 2 -ᵥ t.points 0‖ = dist (t.points 0) (t.points 2) := by
    rw [← dist_eq_norm_vsub V, dist_comm]
  refine ⟨hu, hv, ?_⟩
  rw [inner_eq_norm, vsub_sub_vsub_cancel_right, hu, hv, ← dist_eq_norm_vsub V]

lemma inc_inner (t : Triangle ℝ P) :
    let p := dist (t.points 0) (t.points 1)
    let q := dist (t.points 0) (t.points 2)
    let m := dist (t.points 1) (t.points 2)
    let w1 := t.excenterWeights ∅ 1
    let w2 := t.excenterWeights ∅ 2
    ⟪t.incenter -ᵥ t.points 0, t.points 1 -ᵥ t.points 0⟫ = w1 * p ^ 2 + w2 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) ∧
    ⟪t.incenter -ᵥ t.points 0, t.points 2 -ᵥ t.points 0⟫ = w1 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) + w2 * q ^ 2 ∧
    ‖t.incenter -ᵥ t.points 0‖ ^ 2 = w1 * (w1 * p ^ 2 + w2 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2)) +
      w2 * (w1 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) + w2 * q ^ 2) := by
  intro p q m w1 w2
  obtain ⟨hu, hv, hc⟩ := edge_facts t
  have hc' : ⟪t.points 2 -ᵥ t.points 0, t.points 1 -ᵥ t.points 0⟫ =
      (p ^ 2 + q ^ 2 - m ^ 2) / 2 := by rw [real_inner_comm]; exact hc
  have hI := incenter_vsub t
  have a1 : ⟪t.incenter -ᵥ t.points 0, t.points 1 -ᵥ t.points 0⟫ =
      w1 * p ^ 2 + w2 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) := by
    rw [hI]
    simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real, hu, hc']
    rfl
  have a2 : ⟪t.incenter -ᵥ t.points 0, t.points 2 -ᵥ t.points 0⟫ =
      w1 * ((p ^ 2 + q ^ 2 - m ^ 2) / 2) + w2 * q ^ 2 := by
    rw [hI]
    simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real, hv, hc]
    rfl
  refine ⟨a1, a2, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [hI]
  have a1' := (real_inner_comm (t.incenter -ᵥ t.points 0) (t.points 1 -ᵥ t.points 0)).trans a1
  have a2' := (real_inner_comm (t.incenter -ᵥ t.points 0) (t.points 2 -ᵥ t.points 0)).trans a2
  rw [inner_add_left, inner_smul_left, inner_smul_left, ← hI, a1', a2']
  simp [w1, w2]

end Geometry


open scoped RealInnerProductSpace in
theorem main : A.Statement := by
  intro V P _ _ _ _ t
  obtain ⟨hOx, hOu, hOv⟩ := circ_inner t
  have hI := inc_inner t
  dsimp only at hI
  obtain ⟨hI1, hI2, hI3⟩ := hI
  have h01 : t.points 0 ≠ t.points 1 := fun h => by simpa using t.independent.injective h
  have h02 : t.points 0 ≠ t.points 2 := fun h => by simpa using t.independent.injective h
  have h12 : t.points 1 ≠ t.points 2 := fun h => by simpa using t.independent.injective h
  have d10 : dist (t.points 1) (t.points 0) = dist (t.points 0) (t.points 1) := dist_comm _ _
  have d20 : dist (t.points 2) (t.points 0) = dist (t.points 0) (t.points 2) := dist_comm _ _
  have d21 : dist (t.points 2) (t.points 1) = dist (t.points 1) (t.points 2) := dist_comm _ _
  have hq := height_sq' t 1 0 2 (by decide) (by decide) (by decide)
  have hq2 := height_sq' t 2 0 1 (by decide) (by decide) (by decide)
  have hq0 := height_sq' t 0 1 2 (by decide) (by decide) (by decide)
  have hRG := circ_formula t
  rw [d10] at hq
  rw [d20, d21] at hq2
  have hp : 0 < dist (t.points 0) (t.points 1) := dist_pos.2 h01
  have hq' : 0 < dist (t.points 0) (t.points 2) := dist_pos.2 h02
  have hm : 0 < dist (t.points 1) (t.points 2) := dist_pos.2 h12
  have hw := fun i => weight_mul_height t i
  have hsum : t.excenterWeights ∅ 0 + t.excenterWeights ∅ 1 + t.excenterWeights ∅ 2 = 1 := by
    have := sum_weights t
    simpa [Fin.sum_univ_three] using this
  obtain ⟨hd2, hEq, hEqv⟩ := core (dist (t.points 0) (t.points 1)) (dist (t.points 0) (t.points 2))
    (dist (t.points 1) (t.points 2)) t.circumradius t.inradius (t.height 0) (t.height 1)
    (t.height 2) (t.excenterWeights ∅ 0) (t.excenterWeights ∅ 1) (t.excenterWeights ∅ 2)
    hp hq' hm t.circumradius_pos t.inradius_pos (t.height_pos 0) (t.height_pos 1)
    (t.height_pos 2) (hw 0) (hw 1) (hw 2) hsum _ rfl
    (by rw [← hq0]) (by rw [hq]; ring) (by rw [hq2]; ring) hRG
  have hdist : dist t.circumcenter t.incenter ^ 2 =
      t.circumradius ^ 2 - (t.excenterWeights ∅ 1 * dist (t.points 0) (t.points 1) ^ 2
        + t.excenterWeights ∅ 2 * dist (t.points 0) (t.points 2) ^ 2)
      + t.excenterWeights ∅ 1 ^ 2 * dist (t.points 0) (t.points 1) ^ 2
      + 2 * t.excenterWeights ∅ 1 * t.excenterWeights ∅ 2 *
        ((dist (t.points 0) (t.points 1) ^ 2 + dist (t.points 0) (t.points 2) ^ 2
          - dist (t.points 1) (t.points 2) ^ 2) / 2)
      + t.excenterWeights ∅ 2 ^ 2 * dist (t.points 0) (t.points 2) ^ 2 := by
    have hxy : ⟪t.circumcenter -ᵥ t.points 0, t.incenter -ᵥ t.points 0⟫ =
        t.excenterWeights ∅ 1 * (dist (t.points 0) (t.points 1) ^ 2 / 2) +
          t.excenterWeights ∅ 2 * (dist (t.points 0) (t.points 2) ^ 2 / 2) := by
      rw [incenter_vsub, inner_add_right, inner_smul_right, inner_smul_right, hOu, hOv]
    rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right _ _ (t.points 0), norm_sub_sq_real, hOx,
      hI3, hxy]
    ring
  have hform : dist t.circumcenter t.incenter ^ 2 =
      t.circumradius * (t.circumradius - 2 * t.inradius) := by
    rw [hdist, hd2]; ring
  have hnn : 0 ≤ t.circumradius * (t.circumradius - 2 * t.inradius) := by
    rw [← hform]; positivity
  have hle : 2 * t.inradius ≤ t.circumradius := by
    by_contra hlt
    push_neg at hlt
    have : t.circumradius * (t.circumradius - 2 * t.inradius) < 0 :=
      mul_neg_of_pos_of_neg t.circumradius_pos (by linarith)
    linarith
  refine ⟨hform, hle, ?_⟩
  rw [equilateral_iff]
  constructor
  · intro hR
    have h0 : dist t.circumcenter t.incenter ^ 2 = 0 := by rw [hform, hR]; ring
    have h0' : dist t.circumcenter t.incenter = 0 := by simpa using h0
    have hOI : t.circumcenter = t.incenter := dist_eq_zero.1 h0'
    rw [hOI] at hOu hOv
    obtain ⟨e1, e2⟩ := hEq (by rw [← hI1, hOu]) (by rw [← hI2, hOv])
    refine ⟨e2, ?_⟩
    rw [d20]; exact e1.symm
  · rintro ⟨e1, e2⟩
    rw [d20] at e2
    exact hEqv e1 e2.symm

end TuriMath.EulerTheoremGeometry
