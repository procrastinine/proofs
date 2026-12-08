import Kpz.Rep.FixedVector
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# The projection onto the fixed vectors of an isometric action

Let a group `G` act linearly and isometrically on a finite-dimensional complex inner product
space `F`, let `fixSub R` be the subspace of fixed vectors and `P` the orthogonal projection onto
it, and let `orbSpan R v` be the span of the vectors `g • v - v`.

* `exists_fixed_mem_closure_convexHull`: the point of least norm of the closed convex hull `K` of
  the orbit of `v` is fixed (`K` is invariant and compact, and its point of least norm is unique),
  and it lies in `v + orbSpan R v`.
* `starProjection_fixSub_eq`: a fixed vector in `v + orbSpan R v` is `P v`, because
  `orbSpan R v` is orthogonal to the fixed vectors.
* (a) `starProjection_fixSub_mem_closure_convexHull`: `P v ∈ K`; hence every continuous convex
  bound that holds on the orbit holds for `P v` (`starProjection_fixSub_le`).
* (b) `map_starProjection_fixSub`: an equivariant linear map between two such spaces commutes
  with the projections.

This replaces Haar averaging over a compact group: no measure, no compactness of the group and
no closure of its image is used.
-/

noncomputable section
open scoped InnerProductSpace

namespace Kpz.Rep

variable {G : Type*} [Group G] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The fixed vectors of a linear action. -/
def fixSub (R : G →* (F →ₗ[ℂ] F)) : Submodule ℂ F where
  carrier := {v | ∀ g, R g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' _ := map_zero _
  smul_mem' c _ hv g := by rw [map_smul, hv g]

lemma mem_fixSub (R : G →* (F →ₗ[ℂ] F)) {v : F} : v ∈ fixSub R ↔ ∀ g, R g v = v := Iff.rfl

/-- The span of the vectors `g • v - v`. -/
def orbSpan (R : G →* (F →ₗ[ℂ] F)) (v : F) : Submodule ℂ F :=
  Submodule.span ℂ (Set.range fun h => R h v - v)

lemma norm_map_of_isometry (R : G →* (F →ₗ[ℂ] F)) (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (x : F) : ‖R g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hR]

/-- `g • v - v` is orthogonal to the fixed vectors. -/
lemma orbSpan_le_orthogonal (R : G →* (F →ₗ[ℂ] F)) (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v : F) : orbSpan R v ≤ (fixSub R)ᗮ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h, rfl⟩
  refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
  rw [inner_sub_right, ← hR h w v, (mem_fixSub R).1 hw h, sub_self]

variable [FiniteDimensional ℂ F]

/-- A fixed vector in `v + orbSpan R v` is the orthogonal projection of `v` onto the fixed
vectors. -/
lemma starProjection_fixSub_eq (R : G →* (F →ₗ[ℂ] F))
    (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) {v m : F} (hm : m ∈ fixSub R)
    (hd : v - m ∈ orbSpan R v) : (fixSub R).starProjection v = m :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm fun w hw => by
    rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal _ _).1 (orbSpan_le_orthogonal R hR v hd) w hw

/-- **The point of least norm of the closed convex hull of an orbit is fixed**, and it lies in
`v + orbSpan R v`. -/
theorem exists_fixed_mem_closure_convexHull (R : G →* (F →ₗ[ℂ] F))
    (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) (v : F) :
    ∃ m ∈ closure (convexHull ℝ (Set.range fun g => R g v)),
      m ∈ fixSub R ∧ v - m ∈ orbSpan R v := by
  set K := closure (convexHull ℝ (Set.range fun g => R g v)) with hK
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
    refine (Metric.isBounded_closedBall (x := (0 : F)) (r := ‖v‖)).subset ?_
    refine closure_minimal (convexHull_min ?_ (convex_closedBall 0 ‖v‖)) Metric.isClosed_closedBall
    rintro _ ⟨g, rfl⟩
    simp [norm_map_of_isometry R hR]
  have hKconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hKne : K.Nonempty := ⟨v, subset_closure (subset_convexHull ℝ _ ⟨1, by simp⟩)⟩
  obtain ⟨m, hmK, hmin⟩ := hKc.exists_isMinOn hKne continuous_norm.continuousOn
  have hinv : ∀ g, ∀ w ∈ K, R g w ∈ K := by
    intro g w hw
    have hc : Continuous (R g) := LinearMap.continuous_of_finiteDimensional _
    have hsub : (R g) '' convexHull ℝ (Set.range fun h => R h v) ⊆
        convexHull ℝ (Set.range fun h => R h v) := by
      have e := LinearMap.image_convexHull ((R g).restrictScalars ℝ) (Set.range fun h => R h v)
      rw [LinearMap.coe_restrictScalars] at e
      rw [e]
      apply convexHull_mono
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨g * h, by simp [map_mul]⟩
    exact closure_mono hsub (image_closure_subset_closure_image hc ⟨w, hw, rfl⟩)
  have hfix : m ∈ fixSub R := by
    intro g
    have hm'K := hinv g m hmK
    have hn : ‖R g m‖ = ‖m‖ := norm_map_of_isometry R hR g m
    have hmid : (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • R g m ∈ K :=
      hKconv hmK hm'K (by norm_num) (by norm_num) (by norm_num)
    have hle : ‖m‖ ≤ ‖(1 / 2 : ℝ) • m + (1 / 2 : ℝ) • R g m‖ := isMinOn_iff.1 hmin _ hmid
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hle
    have hpar := parallelogram_law_with_norm ℂ m (R g m)
    rw [hn] at hpar
    have hsq : ‖m‖ * ‖m‖ ≤ (1 / 2 * ‖m + R g m‖) * (1 / 2 * ‖m + R g m‖) :=
      mul_le_mul hle hle (norm_nonneg _) (by positivity)
    have h0 : ‖m - R g m‖ * ‖m - R g m‖ ≤ 0 := by linarith
    have h1 : ‖m - R g m‖ = 0 := by nlinarith [norm_nonneg (m - R g m)]
    rw [norm_eq_zero, sub_eq_zero] at h1
    exact h1.symm
  have hA : K ⊆ {w | v - w ∈ orbSpan R v} := by
    have hclosed : IsClosed {w : F | v - w ∈ orbSpan R v} :=
      (Submodule.isClosed_of_finiteDimensional _).preimage (continuous_const.sub continuous_id)
    refine closure_minimal (convexHull_min ?_ ?_) hclosed
    · rintro _ ⟨h, rfl⟩
      show v - R h v ∈ orbSpan R v
      rw [← neg_sub]
      exact (orbSpan R v).neg_mem (Submodule.subset_span ⟨h, rfl⟩)
    · intro w1 hw1 w2 hw2 a b _ _ hab
      show v - (a • w1 + b • w2) ∈ orbSpan R v
      have e : v - (a • w1 + b • w2) = a • (v - w1) + b • (v - w2) := by
        have hv : v = (a + b) • v := by rw [hab, one_smul]
        conv_lhs => rw [hv]
        simp only [add_smul, smul_sub]
        abel
      rw [e]
      exact (orbSpan R v).add_mem ((orbSpan R v).smul_of_tower_mem a hw1)
        ((orbSpan R v).smul_of_tower_mem b hw2)
  exact ⟨m, hmK, hfix, hA hmK⟩

/-- **(a)** The projection onto the fixed vectors maps `v` into the closed convex hull of its
orbit. -/
theorem starProjection_fixSub_mem_closure_convexHull (R : G →* (F →ₗ[ℂ] F))
    (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) (v : F) :
    (fixSub R).starProjection v ∈ closure (convexHull ℝ (Set.range fun g => R g v)) := by
  obtain ⟨m, hK, hm, hd⟩ := exists_fixed_mem_closure_convexHull R hR v
  rw [starProjection_fixSub_eq R hR hm hd]
  exact hK

lemma sub_starProjection_fixSub_mem_orbSpan (R : G →* (F →ₗ[ℂ] F))
    (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) (v : F) :
    v - (fixSub R).starProjection v ∈ orbSpan R v := by
  obtain ⟨m, _, hm, hd⟩ := exists_fixed_mem_closure_convexHull R hR v
  rw [starProjection_fixSub_eq R hR hm hd]
  exact hd

/-- **(a), bounds**: a continuous convex function bounded by `c` on the orbit of `v` is bounded
by `c` at `P v` (e.g. an operator norm invariant under the action). -/
theorem starProjection_fixSub_le (R : G →* (F →ₗ[ℂ] F))
    (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfc : Continuous f) {v : F} {c : ℝ} (h : ∀ g, f (R g v) ≤ c) :
    f ((fixSub R).starProjection v) ≤ c := by
  have hconv : Convex ℝ {w | f w ≤ c} := by simpa using hf.convex_le c
  have hS : closure (convexHull ℝ (Set.range fun g => R g v)) ⊆ {w | f w ≤ c} :=
    closure_minimal (convexHull_min (by rintro _ ⟨g, rfl⟩; exact h g) hconv)
      (isClosed_le hfc continuous_const)
  exact hS (starProjection_fixSub_mem_closure_convexHull R hR v)

/-- **(b)** An equivariant linear map commutes with the projections onto the fixed vectors. -/
theorem map_starProjection_fixSub {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    [FiniteDimensional ℂ F'] (R : G →* (F →ₗ[ℂ] F)) (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (R' : G →* (F' →ₗ[ℂ] F')) (hR' : ∀ g x y, ⟪R' g x, R' g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (L : F →ₗ[ℂ] F') (hL : ∀ g x, L (R g x) = R' g (L x)) (v : F) :
    L ((fixSub R).starProjection v) = (fixSub R').starProjection (L v) := by
  symm
  refine starProjection_fixSub_eq R' hR' (fun g => ?_) ?_
  · rw [← hL, (mem_fixSub R).1 ((fixSub R).starProjection_apply_mem v) g]
  · have hle : orbSpan R v ≤ (orbSpan R' (L v)).comap L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      show L (R h v - v) ∈ orbSpan R' (L v)
      rw [map_sub, hL]
      exact Submodule.subset_span ⟨h, rfl⟩
    rw [← map_sub]
    exact hle (sub_starProjection_fixSub_mem_orbSpan R hR v)

end Kpz.Rep
