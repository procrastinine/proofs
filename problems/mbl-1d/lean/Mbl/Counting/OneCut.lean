module

public import Mbl.Counting.Correction
public import Mbl.Counting.Record

/-!
# Testing the cost of an exactly conserved charge on a set of samples

Each finite-volume experiment can use its own Hilbert space, spectrum
of measured charges and joint law of the disorder and observation time.
The event of a small correction need only have the specified probability
on a subsequence of volumes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H : Matrix K K ℂ} {d σ R : ℝ}

/-- Tracial probability of the closed interval of transfers [-a,a]. -/
def inRange (P : I → Matrix K K ℂ) (m : I → ℝ) (H : Matrix K K ℂ) (t a : ℝ) :=
  ∑ i, ∑ j, if |m j - m i| ≤ a then joint P (tracial K) (propagator H (-t)) i j else 0

lemma inRange_nonneg (P : I → Matrix K K ℂ) (m : I → ℝ) (H : Matrix K K ℂ) (t a : ℝ) :
    0 ≤ inRange P m H t a := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split_ifs
  · exact joint_nonneg tracial_pos _ _ _
  · exact le_rfl

lemma inRange_add_tail [Nonempty K] (hH : H.IsHermitian) (hp : Projective P)
    (m : I → ℝ) (t a : ℝ) :
    1 ≤ inRange P m H t a + tail P m (tracial K) (propagator H (-t)) a := by
  have h := joint_normalized hp trace_tracial (propagator_unitary hH.isSelfAdjoint (-t))
  apply h.ge.trans
  rw [inRange, tail, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ joint P (tracial K) (propagator H (-t)) i j := joint_nonneg tracial_pos _ _ _
  split_ifs <;> linarith

theorem correction_range [Nonempty K] (hH : H.IsHermitian) (hp : Projective P)
    {m : I → ℝ} (hd : correctionCost hH (charge P m) ≤ d)
    (hσ : 0 < σ) (hR : 0 < R) (t : ℝ) :
    1 - 4*d^2/(σ^2*R^2) ≤ inRange P m H t (σ*R) := by
  linarith only [inRange_add_tail hH hp m t (σ*R), correction_tail hH hp hd hσ hR t]

/-- A finite quantum experiment including both the time draw and
the disorder. The event G can be any measurable subset of the event
of a small correction. Its probability has the lower bound q. -/
structure CostLaw (d σ q : ℝ) (p : ℝ → ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  K : Type
  I : Type
  [fk : Fintype K]
  [ne : Nonempty K]
  [dec : DecidableEq K]
  [fi : Fintype I]
  P : I → Matrix K K ℂ
  m : I → ℝ
  H : Ω → Matrix K K ℂ
  t : Ω → ℝ
  herm : ∀ ω, (H ω).IsHermitian
  projective : Projective P
  G : Set Ω
  measurable : MeasurableSet G
  fraction : q ≤ μ.real G
  cost : ∀ ω ∈ G, correctionCost (herm ω) (charge P m) ≤ d
  integrable : ∀ R, 0 < R → Integrable (fun ω => inRange P m (H ω) (t ω) (σ*R)) μ
  law : ∀ R, 0 < R → p R = ∫ ω, inRange P m (H ω) (t ω) (σ*R) ∂μ

theorem CostLaw.lower {q : ℝ} {p : ℝ → ℝ} (h : CostLaw d σ q p)
    (hσ : 0 < σ) (hR : 0 < R) :
    q - 4*d^2/(σ^2*R^2) ≤ p R := by
  let _ := h.meas
  let _ := h.prob
  let _ := h.fk
  let _ := h.ne
  let _ := h.dec
  let _ := h.fi
  let b := 4*d^2/(σ^2*R^2)
  have hi : Integrable (h.G.indicator (1 : h.Ω → ℝ)) h.μ :=
    (integrable_const (1 : ℝ)).indicator h.measurable
  have he : (∫ ω, (h.G.indicator (1 : h.Ω → ℝ) ω - b) ∂h.μ) ≤ p R := by
    rw [h.law R hR]
    refine integral_mono (hi.sub (integrable_const b)) (h.integrable R hR) ?_
    intro ω
    dsimp only
    by_cases hg : ω ∈ h.G
    · rw [Set.indicator_of_mem hg]
      exact correction_range (h.herm ω) h.projective (h.cost ω hg) hσ hR (h.t ω)
    · rw [Set.indicator_of_notMem hg]
      exact (sub_nonpos.mpr (show 0 ≤ b by unfold b; positivity)).trans (inRange_nonneg _ _ _ _ _)
  rw [integral_sub hi (integrable_const b),
    integral_indicator_one h.measurable, integral_const, probReal_univ, one_smul] at he
  exact (sub_le_sub h.fraction (le_refl b)).trans he

/-- A common finite correction for a fraction strictly above half
forces a positive infinite-time spin memory on the line. -/
theorem spin_of_correction {T V : Type*} {l : Filter T} [l.NeBot] {v : Filter V}
    {D b m : ℝ} {M : T → ℝ} {p : T → ℝ → ℝ} {q : V → ℝ} {f : V → T → ℝ → ℝ}
    (hD : 0 ≤ D) (hD2 : 2 ≤ D^2) (hb : 1/2 < b) (hσ : 0 < σ)
    (hq : ∃ᶠ j in v, b ≤ q j)
    (hex : ∀ j i, Nonempty (CostLaw d σ (q j) (f j i)))
    (hvol : ∀ᶠ i in l, ∀ R, 0 < R → Tendsto (fun j => f j i R) v (𝓝 (p i R)))
    (hw : ∀ᶠ i in l, Retention.Window D (p i) (M i))
    (hM : Tendsto M l (𝓝 m)) : 0 < m :=
  Retention.one_cut hD hD2 hb hσ hq (fun j i _ hR => (hex j i).some.lower hσ hR) hvol hw hM

end Mbl.Counting
