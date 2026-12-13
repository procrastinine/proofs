import Kpz.Profile.ScatterGaugeTimeDamping
import Kpz.Profile.ScatterGaugePoissonMean

/-!
# The physical time vector from moving lists

For each generator and fixed shear, the actual Poisson list converges
in mean squared cut norm to time one followed by the corresponding
microscopic translation phase. All three approximating parameters
are common to the finitely many charge directions.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

variable [NeZero (d-1)]

def SampleEstimate [NeZero m] (J : JointRows hS q Q κ) (C : Cutoff)
    (f : Family e η) (N s δ : ℝ) : Prop :=
  let F := oneFactor J C e N s
  let g := movingTarget J N s
  (∀ᵐ u ∂ensemble C d f, Integrable
      (cutDensity (signalPhase g) (fun p => sampleProduct (F p) u)) (brillouin ⊗ₘ κ)) ∧
    Integrable (sampleCost κ N F g) (ensemble C d f) ∧
    (∫ u, sampleCost κ N F g u ∂ensemble C d f) ≤ δ

theorem SampleEstimate.of_phase [NeZero m] (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ)
    (h : MomentBudget C d B) (f : Family e η)
    (hs : |s| ≤ 1) (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i)
    (hn : 0 < N) (hT : 0 < T) {δ δ' : ℝ}
    (hc : PhaseEstimate κ N (movingTime J C e N s) (movingTarget J N s) δ)
    (hd : δ+(2*(2*lossRate d B η)*T+16/T) ≤ δ') :
    SampleEstimate J C f N s δ' := by
  have hv : 0 ≤ η := (f.pos 0).le.trans (f.small _)
  have hb := h.nonneg
  obtain ⟨hi,hg,he⟩ := sample_estimate (factor_measurable J C e N s) (factor_unit J C e N s)
    (time_damping J (S.V.herm j) (S.V.trace_T j) (basis_charge S j).2 h f hs hM)
    (by unfold lossRate; positivity) hT hn (imaginary J C f N s) hc
  exact ⟨hi,hg,he.trans hd⟩

lemma loss_limit (d : ℕ) (B : ℝ) :
    Tendsto (fun z : Stage => lossRate d B z.2.1) stages (𝓝 0) := by
  simpa [lossRate] using
    (cutoff_limit.mono_right nhdsWithin_le_nhds).const_mul (1152*d*(d-1:ℕ)*B)

theorem temporal_samples (C : Cutoff) (hs : |s| ≤ 1) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ)
    (hJ : J.Physical) (hP : S.h = swapM) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ (_ : NeZero z.1) (f : Family (widths z) z.2.1),
      SampleEstimate J C f (lattice z) s δ := by
  obtain ⟨B,hB⟩ := moment_budget C d
  let T := 64/δ
  have ht : 0 < T := by unfold T;positivity
  have he : 16/T = δ/4 := by unfold T;field_simp;norm_num
  filter_upwards [stage_ok d,moving_limit C hs j J hJ hP (δ/2) (by positivity),
    (loss_limit d B).eventually (gt_mem_nhds (show 0 < δ/(16*T) by positivity))]
    with z hz hc hd hm f
  have h₁ : lossRate d B z.2.1 < δ/(16*T) := hd
  rw [lt_div_iff₀ (by positivity)] at h₁
  exact SampleEstimate.of_phase j J hB f hs hz.2.2 hz.2.1 ht hc (by linarith)

theorem temporal_lists (C : Cutoff) (hs : |s| ≤ 1)
    {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
    (J : ∀ i, JointRows hS (S.V.T i) (normalizedProbe (S.V.T i)) (κ i))
    (hJ : ∀ i, (J i).Physical) (hP : S.h = swapM) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ (_ : NeZero m) (f : Family (cutoffs m η) η), ∀ᶠ N : ℝ in atTop,
        ∀ i, SampleEstimate (J i) C f N s δ := by
  have h : ∀ᶠ z in stages, ∀ i, ∀ (_ : NeZero z.1) (f : Family (widths z) z.2.1),
      SampleEstimate (J i) C f (lattice z) s δ :=
    eventually_all.mpr fun i => temporal_samples C hs i (J i) (hJ i) hP hδ
  rw [stages,eventually_curry_iff] at h
  filter_upwards [h,eventually_ge_atTop 1] with m hm hn
  rw [eventually_curry_iff] at hm
  filter_upwards [hm,cutoffs_ok hn] with η hη f
  have hm' : NeZero m := ⟨by omega⟩
  exact ⟨hm',f,hη.mono fun N hN i => hN i hm' f⟩

end Kpz.Profile.Gauge.Shear
