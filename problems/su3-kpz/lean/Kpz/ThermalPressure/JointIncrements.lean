import Kpz.ThermalPressure.JointChord

/-!
# Cut correlations sufficient for thermal phase increments
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

open Kpz.ThermalState.Fusion
variable {d : ℕ} {i : RowIndex d} {z : ℂ}
  {F : RowFamily E e d} {A : Model E F.operators ρ} {D : Transform ρ e}

namespace RowFamily

open PhaseEnergy RowSum Jet.Strip
variable (A : Model E F.operators ρ) (D : Transform ρ e)
    {Y : RowIndex d → ℂ → H} {x h t : ℝ} {v : H}

open Scatter.Cell
variable {s : Set X} {k δ σ K L B T M r : ℝ}

/-- Only real-axis cut correlations are differentiated. The last
primitive compares the paired row with two repeated real rows. -/
structure IncrementDecay (F : RowFamily E e d) (Y : RowIndex d → ℂ → H)
    (M r h K : ℝ) : Prop where
  single : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ r →
    Decays E K (width i + |x|) (width i) (F.b i x)
  adjacent : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ r →
    Decays E K (width i + |x|) 1 (F.b i x - F.b (nextRow i) x)
  difference : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ r →
    Decays E K (width i + |x|) 1 (derivativeCut F i x h)
  paired : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ r →
    ∀ t : ℝ, |t| < 1 → ∃ v, Y i x - Y i (edge x (-t/2)) = v - E.T (-1) v ∧
      Decays E K (width i + |x|) 1 v

variable {A D}
  (I : Arc A s k δ σ) (he : ‖e‖ = 1) (hc : e ∈ E.core)
  (hC : Cost E e δ σ B L h K)
  (hF : IncrementDecay F Y M r h K)

lemma scale_large (i : RowIndex d) (x : ℝ) : 1 ≤ width i + |x| :=
  le_add_of_le_of_nonneg (by unfold width; simp) (abs_nonneg _)

include I he hc hC hF

theorem bound_one (D : Transform ρ e) (hi : i ∈ rowSupport d M) (hx : width i + |x| ≤ r) :
    SquareBound ((cyclicLaw ρ e).restrict s) (fun y => 1-(extend A D i).F y x)
      (rate δ σ K * width i * (width i + |x|)) := by
  refine I.projected D he hc hC.large hC.static (scale_large i x) (by unfold width; simp)
    (cut_mem A i x) (hF.single i hi x hx)
    (measurable_const.sub ((extend A D i).measurable_value _)) (fun y => ?_) ?_
  · exact (norm_sub_le _ _).trans (by rw [norm_one,real_unit ((extend A D i).phase y)]; norm_num)
  · exact (coeff_cut A D i x).mono fun y hy => congrArg norm hy

theorem bound_adjacent (D : Transform ρ e) (hi : i ∈ rowSupport d M)
    (hx : width i + |x| ≤ r) :
    SquareBound ((cyclicLaw ρ e).restrict s)
      (fun y => (extend A D (nextRow i)).F y x-(extend A D i).F y x)
      (rate δ σ K * (width i + |x|)) := by
  have hv := (cyclicSpace ρ e).sub_mem (cut_mem A i x) (cut_mem A (nextRow i) x)
  rw [← mul_one (rate δ σ K)]
  refine I.projected D he hc hC.large hC.static (scale_large i x) le_rfl hv
    (hF.adjacent i hi x hx)
    (((extend A D (nextRow i)).measurable_value _).sub ((extend A D i).measurable_value _))
    (fun y => ?_) ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [real_unit ((extend A D (nextRow i)).phase y),real_unit ((extend A D i).phase y)]
    norm_num
  · exact (coeff_change A D i _ x x).mono fun y hy => congrArg norm hy

end RowFamily

end Joint

end Kpz.ThermalPressure
