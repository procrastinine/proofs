import Kpz.Profile.ScatterPolar

/-!
# Invariance of the independent plane law under an exchange

An equivariant map taking each point to its own orbit preserves every
invariant probability law for a compact group. The proof averages once
over the group. It does not require any measurable choice of a group
element taking an input pair to an output pair.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Matrix

namespace Kpz.Profile.Scatter

section Orbit

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Averaging an invariant law along the group orbits. The inverse in
the integrand permits use of left invariance alone. -/
private lemma orbit_average {act : G → X → X} (hc : Continuous (Function.uncurry act))
    (hinv : ∀ u, MeasurePreserving (act u) μ μ) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, ∫ u, f (act u⁻¹ x) ∂(Measure.haar : Measure G) ∂μ) =
      (Measure.haar : Measure G).real Set.univ * ∫ x, f x ∂μ := by
  have hi : Integrable (Function.uncurry fun x u => f (act u⁻¹ x))
      (μ.prod (Measure.haar : Measure G)) :=
    Coherent.integrable_cont (hf.comp (hc.comp (continuous_snd.inv.prodMk continuous_fst)))
  rw [integral_integral_swap hi]
  have he (u : G) : (∫ x, f (act u⁻¹ x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map (hinv u⁻¹).measurable.aemeasurable hf.aestronglyMeasurable,
      (hinv u⁻¹).map_eq]
  simp_rw [he]
  rw [integral_const, smul_eq_mul]

theorem equivariant_preserving {act : G → X → X} (hc : Continuous (Function.uncurry act))
    (hmul : ∀ u v x, act (u * v) x = act u (act v x))
    (hinv : ∀ u, MeasurePreserving (act u) μ μ) {T : X → X} (hT : Continuous T)
    (hequiv : ∀ u x, T (act u x) = act u (T x))
    (horbit : ∀ x, ∃ v, T x = act v x) :
    MeasurePreserving T μ μ := by
  refine ⟨hT.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  apply mul_left_cancel₀ (measureReal_univ_ne_zero (μ := (Measure.haar : Measure G)))
  have hft : Continuous fun x => f (T x) := f.continuous.comp hT
  rw [← orbit_average hc hinv hft, ← orbit_average hc hinv f.continuous]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ u, f (T (act u⁻¹ x)) ∂(Measure.haar : Measure G)) =
    ∫ u, f (act u⁻¹ x) ∂(Measure.haar : Measure G)
  obtain ⟨v, hv⟩ := horbit x
  have h := integral_mul_left_eq_self (μ := (Measure.haar : Measure G))
    (fun u : G => f (act u⁻¹ x)) v⁻¹
  simp only [_root_.mul_inv_rev, inv_inv, hmul] at h
  simp only [hequiv, hv]
  exact h

end Orbit

/-- Orthogonal planes represented by their unique projections. A fixed
rank may be imposed on the probability measure. -/
abbrev Plane (d : Type) [Fintype d] := {P : Matrix d d ℂ // IsStarProjection P}

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

open scoped Matrix.Norms.L2Operator in
lemma compact_unitary : CompactSpace (unitaryGroup d ℂ) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Matrix d d ℂ) 1).of_isClosed_subset isClosed_unitary ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarRing.norm_coe_unitary (⟨U, hU⟩ : unitary (Matrix d d ℂ))).le

open scoped Matrix.Norms.L2Operator in
instance compact_plane : CompactSpace (Plane d) := by
  refine (isCompact_iff_compactSpace (s := {P : Matrix d d ℂ | IsStarProjection P})).mp ?_
  refine (isCompact_closedBall (0 : Matrix d d ℂ) 1).of_isClosed_subset ?_ ?_
  · have h₁ : IsClosed {P : Matrix d d ℂ | P * P = P} :=
      isClosed_eq (continuous_id.mul continuous_id) continuous_id
    have h₂ : IsClosed {P : Matrix d d ℂ | star P = P} := isClosed_eq continuous_id.star continuous_id
    have he : {P : Matrix d d ℂ | IsStarProjection P} =
        {P | P * P = P} ∩ {P | star P = P} := by
      ext P
      exact isStarProjection_iff P
    rw [he]
    exact h₁.inter h₂
  · intro P hP
    rw [Metric.mem_closedBall, dist_zero_right]
    exact IsStarProjection.norm_le P hP

/-- A unitary acting on a plane. -/
def rotatePlane (U : unitaryGroup d ℂ) (P : Plane d) : Plane d :=
  ⟨rotate U P.val, rotate_proj (UnitaryGroup.star_mul_self U) P.property⟩

lemma rotatePlane_mul (U V : unitaryGroup d ℂ) (P : Plane d) :
    rotatePlane (U * V) P = rotatePlane U (rotatePlane V P) :=
  by
    apply Subtype.ext
    change rotate (U.val * V.val) P.val = rotate U.val (rotate V.val P.val)
    exact rotate_comp _ _ _

lemma continuous_rotatePlane : Continuous (Function.uncurry (rotatePlane (d := d))) := by
  have hu : Continuous fun p : unitaryGroup d ℂ × Plane d => p.1.val := continuous_fst.subtype_val
  have hp : Continuous fun p : unitaryGroup d ℂ × Plane d => p.2.val := continuous_snd.subtype_val
  exact ((hu.matrix_mul hp).matrix_mul hu.matrix_conjTranspose).subtype_mk _

variable (a b : RowLabel) (hne : a.v ≠ b.v)

/-- The explicit adjacent update on the compact space of pairs of planes. -/
def exchangePair (p : Plane d × Plane d) : Plane d × Plane d :=
  let he := exchange_proj a b hne p.1.property p.2.property
  (⟨_, he.1⟩, ⟨_, he.2⟩)

lemma continuous_exchangePair : Continuous (exchangePair (d := d) a b hne) := by
  have hp : Continuous fun p : Plane d × Plane d => p.1.val := continuous_fst.subtype_val
  have hq : Continuous fun p : Plane d × Plane d => p.2.val := continuous_snd.subtype_val
  have h := exchange_continuous a b hne (fun p => p.1.property) (fun p => p.2.property) hp hq
  exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

private lemma continuous_pair_rotation :
    Continuous (Function.uncurry
      (fun u : unitaryGroup d ℂ => Prod.map (rotatePlane u) (rotatePlane u))) := by
  let F := Function.uncurry (rotatePlane (d := d))
  let g₁ (p : unitaryGroup d ℂ × Plane d × Plane d) := (p.1, p.2.1)
  let g₂ (p : unitaryGroup d ℂ × Plane d × Plane d) := (p.1, p.2.2)
  change Continuous (fun p => ((F ∘ g₁) p, (F ∘ g₂) p))
  have h₁ : Continuous g₁ := continuous_fst.prodMk continuous_snd.fst
  have h₂ : Continuous g₂ := continuous_fst.prodMk continuous_snd.snd
  have ht : Continuous F := continuous_rotatePlane
  exact (ht.comp h₁).prodMk (ht.comp h₂)

open scoped Matrix.Norms.L2Operator in
/-- The two output planes have their original independent laws. In
particular this applies when the two ranks are different. -/
theorem exchangePair_preserving {μ ν : Measure (Plane d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ U, MeasurePreserving (rotatePlane U) μ μ)
    (hν : ∀ U, MeasurePreserving (rotatePlane U) ν ν) :
    MeasurePreserving (exchangePair a b hne) (μ.prod ν) (μ.prod ν) := by
  let _ : CompactSpace (unitaryGroup d ℂ) := compact_unitary
  let act (u : unitaryGroup d ℂ) := Prod.map (rotatePlane u) (rotatePlane u)
  have hc : Continuous (Function.uncurry act) := continuous_pair_rotation (d := d)
  refine equivariant_preserving (act := act) (T := exchangePair a b hne) hc ?_
    (fun u => (hμ u).prod (hν u))
    (continuous_exchangePair a b hne) ?_ ?_
  · intro u v p
    refine Prod.ext ?_ ?_
    · exact rotatePlane_mul u v p.1
    · exact rotatePlane_mul u v p.2
  · intro u p
    have h := exchange_equivariant a b (UnitaryGroup.star_mul_self u) p.1.val p.2.val
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro p
    obtain ⟨U, hU, he⟩ := exchange_orbit a b hne p.1.property p.2.property
    refine ⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

end Kpz.Profile.Scatter
