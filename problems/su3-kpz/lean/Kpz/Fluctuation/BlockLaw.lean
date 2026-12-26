import Kpz.Fluctuation.BlockProbe

/-!
# The limiting law of a measured difference

Translate both readings so that the initial block starts at the origin.
The limiting characteristic function is then that of the increment
of a single scalar process on the Gaussian field.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory Kpz.ModeExclusion Kpz.ModeExclusion.Counting Kpz.ModeExclusion.Microscopic
open Kpz.ModeExclusion.Microscopic.Interval Kpz.Yangian.Periodic

variable {v : Space d}

lemma RealVector.translate (hv : RealVector v) (x : ℝ) :
    RealVector (translation d x v) := by
  obtain ⟨V,hV,he⟩ := shift_action (d:=d) ⟨_,offset_limit x⟩
  rw [translation,← he]
  exact RealVector.substitute hV hv

lemma translation_law (v : Space d) (x : ℝ) :
    (fieldLaw d).map (reading (translation d x v)) = (fieldLaw d).map (reading v) := by
  obtain ⟨V,hV,he⟩ := shift_action (d:=d) ⟨_,offset_limit x⟩
  rw [translation,← he]
  have h : reading (V v) =ᵐ[fieldLaw d] (reading v) ∘ hV.transform :=
    (hV.substitute_ae v).mono fun _ h => congrArg Complex.re h
  rw [Measure.map_congr h,← Measure.map_map (reading_measurable _) hV.preserving.measurable,
    hV.preserving.map_eq]

lemma process_measurable (hd : 2 ≤ d) (ht : trace q = 0) (t x : ℝ) :
    Measurable (ModeExclusion.change (exchangeProcess hd ht) t x) :=
  (reading_measurable _).sub (reading_measurable _)

lemma change_law (hd : 2 ≤ d) (ht : trace q = 0) (t x y : ℝ) :
    (fieldLaw d).map (reading (fieldBlock hd ht t x - translation d y (unitBlock ht))) =
      (fieldLaw d).map (ModeExclusion.change (exchangeProcess hd ht) t (x-y)) := by
  have hz : fieldBlock hd ht 0 0 = unitBlock ht := by
    rw [fieldBlock,translation_zero,flow_apply,evolution_zero]
  have he : fieldBlock hd ht t x - translation d y (unitBlock ht) =
      translation d y (fieldBlock hd ht t (x-y) - fieldBlock hd ht 0 0) := by
    rw [hz,fieldBlock,fieldBlock,map_sub,← translation_time,translation_add,add_sub_cancel]
  rw [he,translation_law]
  apply Measure.map_congr
  let a := fieldBlock hd ht t (x-y)
  let b := fieldBlock hd ht 0 0
  change reading (a-b) =ᵐ[fieldLaw d] reading a - reading b
  filter_upwards [Lp.coeFn_sub (random d a) (random d b)] with ω h
  simp only [reading,map_sub,h,Pi.sub_apply,Complex.sub_re]

theorem wavePair_charFun (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0)
    (t i j : ℕ) (r : ℝ) :
    Tendsto (fun N => wavePair q N t i j r) atTop
      (𝓝 (charFun ((fieldLaw d).map
        (ModeExclusion.change (exchangeProcess hd ht) t ((i:ℝ)-j))) r)) := by
  have hr := unitBlock_real hh ht
  have hs : RealVector (fieldBlock hd ht t i - translation d j (unitBlock ht)) :=
    (RealVector.substitute (flow_substitutes hd t) (hr.translate i)).sub (hr.translate j)
  rw [← change_law,hs.charFun]
  exact wavePair_limit hd hh ht t i j r

theorem block_law (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (t i j : ℕ) :
    Tendsto (fun N => readings (bulkOutcomes hh N t i j)) atTop
      (𝓝 (target (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht) t ((i:ℝ)-j)))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro r
  have h := wavePair_charFun hd hh ht t i j
  have ha := ((h r).add ((Complex.continuous_conj.tendsto _).comp (h (-r)))).div_const (2:ℂ)
  rw [charFun_neg,starRingEnd_self_apply,add_self_div_two] at ha
  exact ha.congr fun N => (bulk_charFun hh N t i j r).symm

theorem measured_field (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0)
    {b : ℕ → ℤ} {L : ℕ → ℕ}
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z) :
    MatchesReadings hh b L (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht)) :=
  fun t _ i j => bulk_to_readings hh hframe (block_law hd hh ht t i j)

theorem field_cumulants (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    MatchesCounts q (statistic (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht))) := by
  intro t ht' i j
  have h := readings_limit hh ht hn center_frame (measured_field hd hh ht center_frame t ht' i j)
  change Tendsto _ _ (𝓝 (cumulant ((fieldLaw d).map _) id)) at h
  rw [cumulant_map (process_measurable _ _ _ _).aemeasurable] at h
  exact h

end Kpz.Fluctuation
