import Kpz.ThermalCorrected.ResponseCoefficient
import Kpz.ThermalCorrected.IsotropicPowers

/-!
# The thermal line from finite response and erasure estimates

The measured coefficient is a limit of the original current
overlap. The commutator at the ends then identifies its zeros
using a static susceptibility. The transport conclusions apply
to every nonzero linear combination of the physical spins.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.Yangian.Corrected

variable {S : Cartesian (One d)} {q p z : One d} {v : Fin 3 → ℝ}
    {i j : Fin n}

open Kpz.ThermalCurrent

variable {κ : ℝ} (Y : ∀ n, Obs d (n+1))

def measuredOverlap (η : Bond d) (q : One d) (β : ℝ) :=
  (limUnder atTop fun m => Kpz.ThermalState.overlap (η.HZ 0 (2*m+1))
    (Kpz.Yangian.left (centralCut m) q) (Y (2*m)) β).re

def slopeAt (η : Bond d) (q : One d) (β : ℝ) :=
  measuredOverlap Y η q β / (6*Kpz.ThermalState.susceptibility η q β)

theorem upper_thermal {Z : Spectrum} (h : UpperArc Z.currentMass) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → w ≤ 1 → Z.currentMass k w ≤ C*w^(2/3-ε) := by
  let a := min ε (1/3)
  have ha : 0 < a := lt_min hε (by norm_num)
  obtain ⟨C,hC,hm⟩ := Z.currentMass_bound h
    (show 0 < 2/3-a by linarith [show a ≤ 1/3 from min_le_right ..])
    (by linarith)
  refine ⟨C,hC,fun k w hw hw' => (hm k w hw).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hw hw'
    (sub_le_sub_left (min_le_left ..) _)) hC.le

namespace Isotropic

variable (h : Isotropic η S)
    (he : ∀ᶠ n in atTop, spinDeriv (η.HZ 0 (n+1)) (Y n) =
      (κ:ℂ) • (loc 0 (S 2) - loc (Fin.last n) (S 2)))
include h he

theorem measured_limit (β : ℝ) :
    Tendsto (fun m => Kpz.ThermalState.overlap (η.HZ 0 (2*m+1))
      (Kpz.Yangian.left (centralCut m) (S 2)) (Y (2*m)) β) atTop
      (𝓝 ((κ:ℂ) * edgeResponse η β (S 2))) :=
  corrected_overlap (h.herm 2) (h.basis_zero 2 β)
    (fun n => η.HZ 0 (n+1)) Y (Eventually.of_forall fun _ => Commute.refl _) he

theorem measured_formula :
    measuredOverlap Y η (S 2) = fun β => κ * edgeResponse η β (S 2) := by
  ext β
  rw [measuredOverlap,(h.measured_limit Y he β).limUnder_eq,← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem measured_analytic :
    AnalyticOnNhd ℝ (measuredOverlap Y η (S 2)) Set.univ := by
  rw [h.measured_formula Y he]
  exact fun x hx => analyticAt_const.mul (edgeResponse_beta η (h.herm 2) (h.basis_zero 2) x hx)

theorem measured_nonzero (hκ : κ ≠ 0) (hn : S 2 ≠ 0) :
    measuredOverlap Y η (S 2) 0 ≠ 0 := by
  rw [h.measured_formula Y he]
  exact mul_ne_zero hκ (edgeResponse_trace_pos η (h.basis_trace 2) (h.herm 2) hn).ne'

omit he in
theorem transport {β : ℝ} (hs : SmallWaves η (S 2) β)
    (hl : LinearResponse η (S 2) β (slopeAt Y η (S 2) β))
    (hn : measuredOverlap Y η (S 2) β ≠ 0) (hv : component S v ≠ 0) :
    ThreeHalves η (component S v) β := by
  have hp := (GibbsLimit.canonical η β).susceptibility_positive
    (S 2) (h.basis_trace 2) (h.basis_nonzero hv)
  rw [static_eq _ (h.herm 2) (h.basis_zero 2 β)] at hp
  exact h.threeHalves hs
    (hl.large (h.conserves 2) (div_ne_zero hn (by positivity))) hv

/-- The upper estimate remains valid at every exceptional point. The
lower estimate and both physical limits follow away from those points. -/
theorem thermal_line (hκ : κ ≠ 0) (hn : S 2 ≠ 0)
    (hs : ∀ β, SmallWaves η (S 2) β)
    (hl : ∀ β, LinearResponse η (S 2) β (slopeAt Y η (S 2) β)) :
    let L := measuredOverlap Y η (S 2)
    (L = fun β => κ * edgeResponse η β (S 2)) ∧
    AnalyticOnNhd ℝ L Set.univ ∧ L 0 ≠ 0 ∧
    (∀ K : Set ℝ, IsCompact K → {β ∈ K | L β = 0}.Finite) ∧
    (∀ β v, ∀ hv : component S v ≠ 0, ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → w ≤ 1 →
        (thermalCharge η β (component S v) (h.component_conserved v) (h.component_trace v)
          hv).spectrum.symm.currentMass k w ≤ C*w^(2/3-ε)) ∧
    (∀ β, L β ≠ 0 → ∀ v, component S v ≠ 0 → ThreeHalves η (component S v) β) := by
  have ha := h.measured_analytic Y he
  have hz := h.measured_nonzero Y he hκ hn
  exact ⟨h.measured_formula Y he,ha,hz,fun K hk => finite_zeros ha hz hk,
    fun β _ hv _ hε => upper_thermal (h.upper (hs β) hv) hε,
    fun β hh _ hv => h.transport Y (hs β) (hl β) hh hv⟩

end Isotropic
end Kpz.ThermalTransport.FiniteRow

