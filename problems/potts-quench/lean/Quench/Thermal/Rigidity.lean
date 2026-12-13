module

public import Quench.Thermal.Continuation
public import Mathlib.Analysis.Complex.Liouville

/-!
# Rigidity of a normalized radial amplitude

Two continuation intervals, of radii θ and π−θ centered at 0 and iπ,
leave only two points per period. The off-axis power bound removes
these points. Periodicity and boundedness at the two real ends then
give constancy by Liouville's theorem.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex Metric
open scoped Real

namespace Quench.Thermal

structure RadialData (F : ℂ → ℂ) (θ x b : ℝ) : Prop where
  angle : θ ∈ Ioo 0 π
  power : b ≤ 2 ∧ b < 1+x
  analytic : ∀ z ∈ offAxis, AnalyticAt ℂ F z
  periodic : ∀ z ∈ offAxis, F (translate (2*π) z) = F z
  central : ∀ z, |z.im| < θ → Continues F z
  adjacent : ∀ z, |z.im-π| < π-θ → Continues F z
  edges : ∀ z, z.re = 0 → |z.im| = θ → AxisBound F z x b
  ends : ∃ R M : ℝ, ∀ z ∈ offAxis, R ≤ |z.re| → ‖F z‖ ≤ M

variable {F : ℂ → ℂ} {z c : ℂ} {θ x b : ℝ}

theorem period_reduction (z : ℂ) :
    ∃ n : ℤ, |(translate (n • (2*π)) z).im| ≤ π := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) z.im (-π)
  refine ⟨-m,?_⟩
  rw [translate_im,neg_smul,← sub_eq_add_neg,abs_le]
  exact ⟨hm.1,by linarith [hm.2]⟩

theorem translate_mem (t : ℝ) (h : z ∈ offAxis) : translate t z ∈ offAxis := by
  change (translate t z).re ≠ 0
  rw [translate_re]
  exact h

theorem RadialData.period (h : RadialData F θ x b) (n : ℤ) (hz : z ∈ offAxis) :
    F (translate (n • (2*π)) z) = F z := by
  have hp : Function.Periodic (fun t => F (translate t z)) (2*π) := by
    intro t
    dsimp only
    rw [← translate_add]
    exact h.periodic _ (translate_mem _ hz)
  simpa [translate] using hp.zsmul n 0

theorem RadialData.away (h : RadialData F θ x b) (hz : |z.im| ≤ π) (hn : |z.im| ≠ θ) :
    Continues F z := by
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact h.central z hl
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  have hθ := h.angle.2
  rcases le_total z.im 0 with hs|hs
  · rw [abs_of_nonpos hs] at hl
    refine Continues.of_shift (t := 2*π) (G := F) (h.adjacent _ ?_)
      (fun w hw => (h.periodic w hw).symm)
    rw [translate_im,abs_lt]
    constructor <;> linarith
  · rw [abs_of_nonneg hs] at hl
    exact h.adjacent z (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem RadialData.at_edge (h : RadialData F θ x b) (hc : c.re = 0) (he : |c.im| = θ) :
    Continues F c := by
  refine Continues.of_bound hc (h.edges c hc he) h.power.1 h.power.2 ?_
  have hn : c ≠ -c := by
    intro h'
    have hi := congrArg im h'
    rw [neg_im] at hi
    have hc' : c.im = 0 := by linarith
    rw [hc',abs_zero] at he
    exact h.angle.1.ne he
  have ht := (continuous_im.abs.tendsto c).eventually (gt_mem_nhds (he.trans_lt h.angle.2))
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,
    (eventually_ne_nhds hn).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hneg hne
  by_cases hr : z.re = 0
  · refine h.away hz.le ?_
    intro hz'
    rcases abs_eq_abs.mp (hz'.trans he.symm) with h₁|h₂
    · exact hne (Complex.ext (hr.trans hc.symm) h₁)
    · exact hneg (Complex.ext (by simp [hr,hc]) (by simpa using h₂))
  · exact extends_self (h.analytic z hr)

theorem RadialData.continues (h : RadialData F θ x b) (z : ℂ) : Continues F z := by
  obtain ⟨n,hn⟩ := period_reduction z
  refine Continues.of_shift (t := n • (2*π)) (G := F) ?_ (fun w hw => (h.period n hw).symm)
  by_cases hr : (translate (n • (2*π)) z).re = 0
  · by_cases he : |(translate (n • (2*π)) z).im| = θ
    · exact h.at_edge hr he
    · exact h.away hn he
  · exact extends_self (h.analytic _ hr)

theorem RadialData.entire (h : RadialData F θ x b) : Differentiable ℂ (extension F) :=
  fun z => (h.continues z).analyticAt.differentiableAt

theorem RadialData.bounded (h : RadialData F θ x b) : Bornology.IsBounded (range (extension F)) := by
  obtain ⟨R,M,hM⟩ := h.ends
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := -R) (b := R)).reProdIm
    (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn
      h.entire.continuous.continuousOn
  have hp : offAxis ⊆ {z | ‖extension F z‖ ≤ max M B} := by
    intro z hz
    change ‖extension F z‖ ≤ max M B
    rw [extension_off (h.analytic _ hz)]
    rcases le_total R |z.re| with hs|hs
    · exact (hM _ hz hs).trans (le_max_left _ _)
    obtain ⟨n,hn⟩ := period_reduction z
    let w := translate (n • (2*π)) z
    have hw := translate_mem (n • (2*π)) hz
    rw [← h.period n hz,← extension_off (h.analytic w hw)]
    exact (hB w ⟨by rw [mem_preimage,show w.re = z.re from translate_re _ _]; exact abs_le.mp hs,
      abs_le.mp hn⟩).trans (le_max_right _ _)
  have hc := (isClosed_le h.entire.continuous.norm continuous_const).closure_subset_iff.mpr hp
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max M B,?_⟩
  rintro _ ⟨z,rfl⟩
  exact hc (offAxis_dense z)

theorem RadialData.constant (h : RadialData F θ x b) (hz : z ∈ offAxis) (hc : c ∈ offAxis) :
    F z = F c := by
  rw [← extension_off (h.analytic z hz),← extension_off (h.analytic c hc)]
  exact h.entire.apply_eq_apply_of_bounded h.bounded z c

end Quench.Thermal
end
