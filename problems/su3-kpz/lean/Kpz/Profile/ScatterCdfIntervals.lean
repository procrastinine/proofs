import Kpz.Profile.ScatterCdfSecant

/-!
# Uniform comparison over intervals

A bound on the mass of intervals of length h for the limiting law
suffices to remove an uncertainty of h in each endpoint. An
order-connected subset of the line is the difference of two lower
sets, so the argument treats unbounded intervals and all choices of
endpoints simultaneously.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ} {h ε κ : ℝ}

namespace Frequency

private lemma classify_lower {s : Set ℝ} (hs : IsLowerSet s)
    (hn : s.Nonempty) (hu : s ≠ univ) :
    ∃ z : ℝ, Iio z ⊆ s ∧ s ⊆ Iic z ∧ MeasurableSet s := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt eq_univ_of_forall hu)
  have hb : BddAbove s := ⟨x,fun y hy => le_of_not_gt (fun h => hx (hs h.le hy))⟩
  let z := sSup s
  have hlo : Iio z ⊆ s := by
    intro y hy
    obtain ⟨u,hu',hy'⟩ := exists_lt_of_lt_csSup hn hy
    exact hs hy'.le hu'
  have hhi : s ⊆ Iic z := fun _ hy => le_csSup hb hy
  refine ⟨z,hlo,hhi,?_⟩
  by_cases hz : z ∈ s
  · rw [Subset.antisymm hhi (fun _ hy => hs hy hz)]
    exact measurableSet_Iic
  have he : s = Iio z := Subset.antisymm (fun y hy =>
    show y < z from lt_of_le_of_ne (hhi hy) (fun h => hz (h ▸ hy))) hlo
  rw [he]
  exact measurableSet_Iio

lemma HalfLineBounds.lower (he : HalfLineBounds μ ν h ε) (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hc : ∀ x, (μ : Measure ℝ).real (Icc x (x+h)) ≤ κ)
    {s : Set ℝ} (hs : IsLowerSet s) :
    MeasurableSet s ∧ |(μ : Measure ℝ).real s - (ν : Measure ℝ).real s| ≤ ε+κ := by
  rcases s.eq_empty_or_nonempty with h|hn
  · subst s
    exact ⟨MeasurableSet.empty,by simp only [measureReal_empty, sub_self,abs_zero];positivity⟩
  by_cases hu : s = univ
  · subst s
    exact ⟨MeasurableSet.univ,by simp only [probReal_univ,sub_self,abs_zero];positivity⟩
  obtain ⟨z,hl,hu',hm⟩ := classify_lower hs hn hu
  have h₁ : (μ : Measure ℝ).real s ≤
      (μ : Measure ℝ).real (Iic (z-h)) + κ := by
    have hs' : s ⊆ Iic (z-h) ∪ Icc (z-h) (z-h+h) := by
      intro y hy
      rcases le_total y (z-h) with h'|h'
      · exact Or.inl h'
      exact Or.inr ⟨h',by rw [sub_add_cancel];exact hu' hy⟩
    exact (measureReal_mono hs').trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (hc _)))
  have h₂ : (μ : Measure ℝ).real (Iio (z+h)) ≤ (μ : Measure ℝ).real s + κ := by
    have hs' : Iio (z+h) ⊆ s ∪ Icc z (z+h) := by
      intro y hy
      rcases lt_or_ge y z with h'|h'
      · exact Or.inl (hl h')
      exact Or.inr ⟨h',le_of_lt hy⟩
    exact (measureReal_mono hs').trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (hc _)))
  refine ⟨hm,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · have hv := (he (z-h)).1
    rw [sub_add_cancel] at hv
    linarith only [hv,h₁,measureReal_mono (μ := (ν : Measure ℝ)) hl]
  linarith only [(he z).2,h₂,measureReal_mono (μ := (ν : Measure ℝ)) hu']

theorem HalfLineBounds.interval (he : HalfLineBounds μ ν h ε) (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hc : ∀ x, (μ : Measure ℝ).real (Icc x (x+h)) ≤ κ)
    {s : Set ℝ} (hs : OrdConnected s) :
    |(μ : Measure ℝ).real s - (ν : Measure ℝ).real s| ≤ 2*(ε+κ) := by
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · subst s
    simp only [measureReal_empty,sub_self,abs_zero]
    positivity
  let U := (upperClosure s : Set ℝ)
  let L := (lowerClosure s : Set ℝ)
  have hU : IsLowerSet Uᶜ := (UpperSet.upper _).compl
  have hL : IsLowerSet L := LowerSet.lower _
  obtain ⟨hu,hu'⟩ := he.lower hε hκ hc hU
  have hl := (he.lower hε hκ hc hL).2
  have hsub : Uᶜ ⊆ L := by
    intro y hy
    exact ⟨x,hx,le_of_not_gt (fun h => hy ⟨x,hx,h.le⟩)⟩
  have hst : s = L \ Uᶜ := by
    rw [sdiff_eq,compl_compl,inter_comm]
    exact hs.upperClosure_inter_lowerClosure.symm
  rw [hst,measureReal_sdiff hsub hu,measureReal_sdiff hsub hu]
  rw [abs_le] at hl hu' ⊢
  constructor <;> linarith

end Frequency
open Frequency

theorem StrongLimit.frequency_interval_rate (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 → ∀ h κ : ℝ, 0 < h → 0 ≤ κ →
      (∀ x, (μ : Measure ℝ).real (Icc x (x+h)) ≤ κ) → ∀ s : Set ℝ, OrdConnected s →
      |(rescaledFrequency hq h₀ ht k : Measure ℝ).real s - (μ : Measure ℝ).real s| ≤
        2*(C*|k|^η/h+κ) := by
  obtain ⟨C,η,hC,hη,he⟩ := H.frequency_half_lines hd hq h₀ ht hμ
  refine ⟨C,η,hC,hη,?_⟩
  intro k hk h κ hh hκ hc s hs
  rw [abs_sub_comm]
  exact (he k hk h hh).interval (by positivity) hκ hc hs

theorem StrongLimit.frequency_cdf_concentration (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p)
    (hα : ∀ x h : ℝ, 0 < h → (μ : Measure ℝ).real (Icc x (x+h)) ≤ A*h^p) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 → ∀ s : Set ℝ, OrdConnected s →
      |(rescaledFrequency hq h₀ ht k : Measure ℝ).real s - (μ : Measure ℝ).real s| ≤
        C*|k|^η := by
  obtain ⟨C,η,hC,hη,he⟩ := H.frequency_interval_rate hd hq h₀ ht hμ
  let r := η/(p+1)
  have hr : 0 < r := by unfold r;positivity
  refine ⟨2*(C+A),r*p,by positivity,by positivity,?_⟩
  intro k hk s hs
  have hk' := abs_pos.mpr hk
  have hh := Real.rpow_pos_of_pos hk' r
  refine (he k hk _ (A*(|k|^r)^p) hh (by positivity) (fun x => hα x _ hh) s hs).trans_eq ?_
  have hf : η = r*p+r := by unfold r;field_simp
  rw [hf,Real.rpow_add hk',Real.rpow_mul hk'.le,← mul_assoc,mul_div_cancel_right₀ _ hh.ne']
  ring

end Kpz.Profile
