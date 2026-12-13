import Kpz.Profile.ScatterClassicalPoisson
import Kpz.Profile.LimitAverage

/-!
# Classical moments on the retained Poisson lists

The list cost is half the sum of two single-list variances minus
the mixed moment. Its expectation is finite for every positive
cutoff below a quarter. A polynomial majorant controls the range
where the asymptotic comparison is unnecessary.
-/

noncomputable section
open Set Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [NeZero d] in
lemma trace_eq_plane_rank (P : Plane (Fin d)) : trace P.val = (P.val.rank : ℂ) := by
  have h : IsIdempotentElem P.val.toLin' := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,←Matrix.toLin'_mul,P.property.isIdempotentElem.eq]
  rw [←Matrix.trace_toLin'_eq,((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace,Matrix.rank,Matrix.toLin'_apply']

omit [DecidableEq ι] in
lemma planeLaws_rank {a : ι → ℕ} (ha : ∀ i, a i ≤ d) :
    ∀ᵐ p ∂Measure.pi (planeLaws d a), ∀ i, (p i).val.rank = a i := by
  refine ae_all_iff.mpr fun i => ?_
  have hp : ∀ᵐ P ∂planeLaws d a i, P ∈ orbit (firstBlock d (a i)) :=
    orbitLaw_supported _
  filter_upwards [(measurePreserving_eval (planeLaws d a) i).quasiMeasurePreserving.ae hp] with p hp
  obtain ⟨u,hu⟩ := hp
  change rotatePlane u (firstBlock d (a i)) = p i at hu
  apply Nat.cast_injective (R := ℂ)
  rw [←trace_eq_plane_rank,←hu]
  exact (rotate_trace (UnitaryGroup.star_mul_self u) _).trans (trace_firstBlock (ha i))

theorem planeCost_expansion (a : ι → ℕ) (Q : Matrix (Fin d) (Fin d) ℂ)
    (L M : List ι) {s : ι → RowLabel} (hs : Separated s (L ++ M)) :
    let ν := planeLaws d a
    let T := orderPlanes a L M d hs
    planeCost a Q L M s =
      ((∫ p, charge s Q L p ^ 2 ∂Measure.pi ν) + (∫ p, charge s Q M p ^ 2 ∂Measure.pi ν) -
        2 * (∫ p, charge s Q L (T p) * charge s Q M p ∂Measure.pi ν)) / 2 := by
  intro ν T
  have h := (permute_exists ν (planeLaws_invariant d a) List.perm_append_comm hs).choose_spec
  let J : Interchange Unit (ι → Plane (Fin d)) (Measure.pi ν) :=
    ⟨1,by simp,T,h.2.1,h.2.2.1⟩
  rw [planeCost_eq a Q L M hs]
  exact classicalCost_eq (planeLaws_invariant d a) hs J Q

namespace Cell

variable [NeZero (d-1)] {C : Cutoff} {B ε N : ℝ}

omit [NeZero (d-1)] in
lemma classical_window (hb : UniformBounds C d B) (he : 0 < ε) (hu : ε < 1/4) :
    Window C d B ε (4/ε) :=
  ⟨hb,NeZero.one_le,he,hu,by positivity,le_of_eq (mul_div_cancel₀ _ he.ne').symm⟩

def expectationBound (Q : Matrix (Fin d) (Fin d) ℂ) (B : ℝ) :=
  probeWeight Q^2/2 * momentConstant 2 * (1+16*d*B)^2

omit [NeZero d] [NeZero (d-1)] in
lemma expectationBound_nonneg (Q : Matrix (Fin d) (Fin d) ℂ) (B : ℝ) :
    0 ≤ expectationBound Q B := by unfold expectationBound momentConstant; positivity

namespace Window

variable (w : Window C d B ε N) (Q : Matrix (Fin d) (Fin d) ℂ) (x t : ℝ)
include w

theorem classical_expansion :
    let ρ := law d w.bounds.one ε x t
    let A := under (classicalRate C d ε x t)
    ∀ᵐ s ∂sampleLaw ρ.mass (ρ.normalize : Measure (Mark d)),
      let a := sampleMarks markHeight s
      let r := sampleMarks (label w.positive) s
      let L := positiveList A (forward d) s
      let M := negativeList A (forward d) s
      let ν := planeLaws d a
      ∃ T : (Fin s.1 → Plane (Fin d)) → Fin s.1 → Plane (Fin d),
        Reorders r (L ++ M) (M ++ L) T ∧
        classicalSample A (forward d) markHeight (label w.positive) Q s =
          ((∫ p, charge r Q L p ^ 2 ∂Measure.pi ν) + (∫ p, charge r Q M p ^ 2 ∂Measure.pi ν) -
            2 * (∫ p, charge r Q L (T p) * charge r Q M p ∂Measure.pi ν)) / 2 := by
  intro ρ A
  filter_upwards [w.distinct_rapidities x t] with s hs a r L M ν
  have hsep : Separated r (L ++ M) :=
    List.Pairwise.imp (fun {_ _} hne he => hne (hs he)) (signedLists_nodup A (forward d) s)
  exact ⟨orderPlanes a L M d hsep,orderPlanes_spec a L M hsep,planeCost_expansion a Q L M hsep⟩

theorem classical_integrable :
    let ρ := law d w.bounds.one ε x t
    Integrable (classicalSample (under (classicalRate C d ε x t)) (forward d)
      markHeight (label w.positive) Q) (sampleLaw ρ.mass ρ.normalize) := by
  intro ρ
  apply integrable_sample_cost (C := probeWeight Q^2/2)
  · exact (measurable_classicalSample (under_measurable (w.classical_density x t).measurable)
      (measurable_forward d) (measurable_height d) (measurable_rapidity d)
      (measurable_width d w.positive) Q).aemeasurable
  exact .of_forall fun s => classicalSample_size s le_rfl fun i =>
    (slab_bounds w.positive w.small (label_in_slab w.positive _)).2

theorem classical_bound :
    |profile Q C w.bounds.one ε x t| ≤
      expectationBound Q B * ((1+|x|+|t|)/ε)^12 := by
  let ρ := law d w.bounds.one ε x t
  let T := (1+|x|+|t|)/ε
  have he := w.positive
  have hu := w.small
  have hT : 1 ≤ T := (one_le_div he).mpr (by linarith [abs_nonneg x,abs_nonneg t])
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hM := sample_moment (sample_length ρ.mass (ρ.normalize : Measure (Mark d))) 2
  have hn : (ρ.mass:ℝ) ≤ 16*d*B*T^6 :=
    (w.marks x t (by norm_num : (0:ℝ)<1) le_rfl).count_le
  have hn' : 1+(ρ.mass:ℝ) ≤ (1+16*d*B)*T^6 := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hT) hn
  have hc : 0 ≤ momentConstant 2 := by unfold momentConstant; positivity
  have hb := w.bounds.one
  rw [profile,dite_eq_left w.positive,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hM.1.const_mul (probeWeight Q^2/2)) ?_).trans ?_
  · filter_upwards with s
    rw [Real.norm_eq_abs]
    exact classicalSample_size s le_rfl fun i =>
      (slab_bounds w.positive w.small (label_in_slab w.positive _)).2
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hM.2 (by positivity : 0 ≤ probeWeight Q^2/2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hn' 2) hc) (by positivity : 0 ≤ probeWeight Q^2/2)).trans_eq ?_
  unfold expectationBound T
  ring

end Window
end Cell
end Kpz.Profile.Scatter
