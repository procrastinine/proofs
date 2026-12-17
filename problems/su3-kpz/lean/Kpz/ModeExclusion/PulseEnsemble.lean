import Kpz.ModeExclusion.PulseComponent
import Kpz.Profile.SharpPhysical

/-!
# Simultaneous spin estimates from microscopic exchange

The integer P fixes a coarse mesh that works for every spin component.
After fixing a macroscopic parameter s, the lattice resolution N tends
to infinity. There is no upper constraint on N at this step.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
variable {D : ChargeSpectrum Q κ} {w z : Hs d} {c : ℂ}
    {T R : Hs d →L[ℂ] Hs d} 
open Poisson
variable {X : Type} {i : Fin n} {idx : X → RowIndex d × Bool}
    {v₀ : X → ℝ} {active : Set X}
variable [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {F : ℝ × Ω → X → ℂ} {m j : ℕ}

open JointRows
variable [NeZero (d-1)] {R W N₀ H₀ L₀ : ℝ} {τ : ℝ≥0}

variable {s : ℝ} {P : ℕ}


set_option maxRecDepth 4096
variable {J₁ : JointRows hS (S.V.T i) Q κ}

omit [IsMarkovKernel κ] [NeZero (d-1)] in
lemma lattice_test (h : J.DerivativeEstimate C) (_hb : UniformBounds C d B)
    (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) :
    ∃ H L : ℝ, 1 ≤ H ∧ ∀ᶠ N : ℝ in atTop,
      ∀ ε : ℝ, Cell.Window C d B ε N → LatticeTest J C B H L N ε := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨H,hH,hc⟩ := Constants.exists_ge d B hL (16*d*B)
  refine ⟨H,L,hc.one,?_⟩
  filter_upwards [h,eventually_ge_atTop (exp 1),eventually_ge_atTop (1:ℝ)]
    with N hN h₁ h₂ ε hε
  have hl := (le_log_iff_exp_le (by positivity : 0 < 2*N)).mpr (by linarith : exp 1 ≤ 2*N)
  exact ⟨hε,hc,hH,h₂,hl,hh,ht,hq,hN _ hε.wide
    (mul_le_of_le_one_left hε.scale.le (by linarith [hε.small]))⟩

theorem component_estimates (hJ : J₁.Physical) (hP : S.h = swapM)
    (hb : UniformBounds C d B) (ht : 0 < t) :
    ∀ᶠ P : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ᶠ N : ℝ in atTop,
      ∀ N₀ m j (g : GridScale P s N N₀ m j), Component hS hb g.scale N t (m*j) i := by
  have hi := (Optical.basis_charge S i).2
  have he := hJ.derivative_estimate hP (S.V.herm i) (S.V.trace_T i) hi C
  obtain ⟨H,δ,A,hh⟩ := he.theory hb (S.V.herm i) (S.V.trace_T i) hi
  obtain ⟨H₀,L₀,_,hl⟩ := lattice_test he hb (S.V.herm i) hi (S.V.trace_T i)
  obtain ⟨c,hc⟩ := eventually_atTop.mp hl
  obtain ⟨_,hg,_⟩ := exchange_limit S.two_le (S.V.herm i) hi (S.V.trace_T i)
  obtain ⟨W,hW,hw⟩ := hg.bounded_waves S.two_le (S.V.herm i) hi (S.V.trace_T i)
  let L := 2+|t|+|t|
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (72*68*A)),
    eventually_ge_atTop (1:ℕ)] with P hp hp'
  filter_upwards [eventually_ge_atTop c,eventually_gt_atTop (4:ℝ),
    eventually_ge_atTop (costFactor A H L H₀*((1+P)*7)^7),
    eventually_ge_atTop (spinConstant S H₀ W t)] with s hs hs' hF hC
  filter_upwards [wave_time hw ht (by positivity : 0 < ((s^68)^7)⁻¹)]
    with N hN N₀ m j g
  have hv := g.large
  have hu : s^68 ≤ (s^68)^72 :=
    le_self_pow₀ (by linarith) (by decide : (72:ℕ) ≠ 0)
  have hr : Reference J₁ hb H δ A ((s^68)^72) N₀ :=
    ⟨hh,hv.trans_le hu,g.fine_bound hp⟩
  have hl := hc N₀ (hs.trans (g.exceeds hp')) _ (hr.window hv hu)
  exact g.component hJ hh hp hl le_rfl hF ht hW.le hC hN

theorem all_components (hS : IsDefiningSU S) (hP : S.h = swapM)
    (hb : UniformBounds C d B) (ht : 0 < t) :
    ∀ᶠ P : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ᶠ N : ℝ in atTop,
      ∀ N₀ m j (g : GridScale P s N N₀ m j),
        ∀ i, Component hS hb g.scale N t (m*j) i := by
  have h (i : Fin n) : ∀ᶠ P : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ᶠ N : ℝ in atTop,
      ∀ N₀ m j (g : GridScale P s N N₀ m j), Component hS hb g.scale N t (m*j) i := by
    obtain ⟨κ,hκ,J,hJ⟩ := exists_physical hS hP (S.V.herm i)
      (Optical.basis_charge S i).2 (S.V.trace_T i)
    exact component_estimates hJ hP hb ht
  filter_upwards [eventually_all.mpr h] with P hp
  filter_upwards [eventually_all.mpr hp] with s hs
  filter_upwards [eventually_all.mpr hs] with N hN N₀ m j g i
  exact hN i N₀ m j g

end Kpz.ModeExclusion.Quantum
