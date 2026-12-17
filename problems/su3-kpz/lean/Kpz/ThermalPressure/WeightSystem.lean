import Kpz.ThermalPressure.WeightContact
import Kpz.ThermalPressure.WeightContinuous

/-!
# Thermal weights on rectangular charts
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ} {A : ∀ i, Rep G (rows i).Aux}
    {r C t : ℝ}

lemma signedWeight_real {P F : Family k} {j : ℕ} {b : ℂ}
    (hw : WeightLaw P F j b) (hr : RealAxis F) (i : RowIndex k) (x : ℝ) :
    (signedWeight F j i x).im = 0 := by
  have he (n : ℕ) : RealAxis (species F n) := by
    induction n with
    | zero => simpa only [show species F 0 = F by funext i; simp [species]] using hr
    | succ n ih =>
      intro i u
      simp only [species,iteratedDeriv_succ]
      exact zero_imag_deriv (hw.smooth.jet n i u).differentiableAt.hasDerivAt.comp_ofReal (ih i)
  have hs : (-1:ℂ)^j / ((2*Real.pi:ℝ):ℂ) = (((-1:ℝ)^j / (2*Real.pi):ℝ):ℂ) := by
    push_cast
    rfl
  rw [signedWeight,hs,Complex.mul_im,Complex.ofReal_im,he]
  ring

variable {u : ℕ} (h : ∀ i, Chart (rows i) (A i) i u)
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))

include h ht hm hl


/-- A derivative in any real direction through a finite list of hierarchy
couplings gives an analytic weight with both the weak identity and width estimates. -/
theorem chart_system (L : Line Q m) (t : ℝ) :
    let Y := tiltJet (ratios L rows) (siteSource site atoms edge) L.a L.b t
    let P := mixedWeight (Y 0)
    WeightLaw P (Y 1) 0 ((deriv (speed site L b) t : ℝ) : ℂ) ∧
    ShiftIdentity site P (Y 1) L.b 0 ∧
    ∀ i u, (signedWeight (Y 1) 0 i u).im = 0 := by
  have hw := (chart_weights h ht hm hl L t).2
  refine ⟨hw,tangent_shift (a:=L.a) (c:=L.b) (hl.regular L) hm ?_ t,
    signedWeight_real hw (tilt_real (hl.regular L) hm _ _ _ _)⟩
  intro s
  rw [←source_line]
  exact hl.equation L s

/-- The time weight has the same identities at every inverse temperature.
Its value at the tracial point is the continuous extension along the given ray. -/
theorem chart_evolution (x : Coeff m) (β : ℝ) :
    let Z := ratios (affine Q 0 x) rows
    let M := siteSource site atoms edge
    let P := mixedWeight (tiltJet Z M 0 x.val β 0)
    let F := dividedTilt Z M x.val β
    WeightLaw P F 1 (timeFactor site Q b x β : ℂ) ∧
    ShiftIdentity site P F x.val 1 ∧
    (∀ i u, (signedWeight F 1 i u).im = 0) ∧
    ∀ i u, Continuous (fun t => signedWeight (dividedTilt Z M x.val t) 1 i u) := by
  let L := affine Q 0 x
  have hw := chart_time h ht hm hl x β
  refine ⟨hw,time_shift (c:=x.val) (hl.regular L) hm ?_ ?_ β,
    signedWeight_real hw ?_,fun i u => (dividedTilt_continuous hm hl x i u).const_mul _⟩
  · intro s
    rw [←source_line]
    exact hl.equation L s
  · exact probability_origin (show L.a = 0 from rfl) _ _
  · rw [dividedTilt]
    split
    · exact tilt_real (hl.regular L) hm _ _ _ _
    intro i u
    simp only [Pi.smul_apply,smul_eq_mul,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_im,
      tilt_real (hl.regular (affine Q 0 x)) hm 0 x.val β 0 i u]
    ring

end Kpz.ThermalPressure
