import Kpz.ThermalDefect.SlotCancellation
import Kpz.ThermalDefect.Conjugate

/-!
# Single-row data for a physical rectangle

All auxiliary spins act on the same physical subspace. Only individual
restrictions and the two ordinary spectral problems are used. No
fusion identity between three auxiliary products is assumed.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion
variable {k a s b : ℕ} [NeZero k] {site i : RowIndex k}
namespace Slots


structure PhysicalFamily (Q : RationalSquare V) (site : RowIndex k) where
  copy : Placement k d (site.1.val+1) (site.2+1)
  row : ℕ → ℕ → SpectralRow Q
  rep : ∀ a s, a ≤ k → RectangleModule (row a s).Aux k a s
  restriction : ∀ a s (ha : a ≤ k), copy.realizes (rep a s ha) (row a s).U
  trivial : ∀ a s, a = 0 ∨ k ≤ a ∨ s = 0 → (row a s).U = fun _ => 1

inductive SpectralData (R : SpectralRow Q) (x : Atoms) : Prop
  | scalar (h : R.U = fun _ => 1) (hx : x = 0)
  | channel {A : LaxFamily.Rep G R.Aux}
      {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
      {P : PairSpectrum A V J} {C : Coordinates J I}
      {S : PairSpectrum A A J'} {C' : Coordinates J' I'}
      (h : C.Matches P) (hp : Phases C) (hs : C'.Matches S) (hc : Phases C')
      (ht : spectralGate S C' 0 = swapM)
      (he : R.U = spectralGate P C) (hx : x = spectralAtoms P C)

namespace SpectralData

variable {R : SpectralRow Q} {x : Atoms}

omit [NeZero d] in
lemma support (h : SpectralData R x) : Supported x 2 ∧ ∀ j, (x j).im = 0 := by
  cases h with
  | scalar h hx => simp [hx,Fusion.Supported]
  | channel h hp hs hc ht he hx =>
    rw [hx]
    exact ⟨hp.support _,spectralAtoms_real _ _⟩

omit [NeZero d] in
lemma regular (h : SpectralData R x) {z : ℂ} (hz : RegularPoint z) :
    RegularGate R.U z := by
  cases h with
  | scalar h hx => rw [h]; exact ⟨isUnit_one,differentiableAt_const _⟩
  | @channel A I J I' J' _ _ _ _ P C S C' h hp hs hc ht he hx =>
    rw [he]
    refine ⟨hp.unit P hz,AnalyticAt.differentiableAt ?_⟩
    unfold spectralGate PairSpectrum.op
    apply Finset.analyticAt_fun_sum
    exact fun j _ => (hp.regular hz j).2.smul analyticAt_const

omit [NeZero d] in
lemma mean (h : SpectralData R x) {z : ℂ} (hz : RegularPoint z) :
    Complex.I * ntr (tangent R.U z) = Fusion.read z x := by
  cases h with
  | scalar he hx =>
    rw [he,hx,map_zero,tangent]
    erw [deriv_const, Matrix.mul_zero, ntr_zero, mul_zero]
  | channel h hp hs hc ht he hx =>
    rw [he,hx]
    exact hp.trace _ hz

theorem paired (h : SpectralData R x) (u y : ℝ) (hy : 0 < y) (hy' : y < 1/2) :
    RealPair R ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I) := by
  cases h with
  | scalar h hx =>
    have hi : ((y:ℂ)*Complex.I).im ∈ Set.Icc 0 (1/2) := by simpa using And.intro hy.le hy'.le
    refine RealPair.of_metric (Channel.side u hi).1 (Channel.side u hi).2 1 1
      (Matrix.one_mul _) (Matrix.one_mul _) ?_
    intro t
    simp [pairPath,ordered,h]
  | @channel A I J I' J' _ _ _ _ P C S C' h hp hs hc ht he hx =>
    have lift (U : ℂ → Term R.Aux d) (hU : ProbeGate Q U) (eq : R.U = U)
        (e : RealPair (Q:=Q) {Aux:=R.Aux,U:=U,gate:=hU}
          ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I)) :
        RealPair R ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I) := by
      subst U
      exact e
    exact lift _ (Channel.probe Q h hp) he (Channel.conjugate Q h hp hs hc ht u y hy.le hy')

end SpectralData


namespace PhysicalFamily

variable (D : PhysicalFamily Q site) {T : AtomTable}

def rows (i : RowIndex k) := D.row (i.1.val+1) (i.2+1)

def spectrum (T : AtomTable) : Prop :=
  ∀ a s, SpectralData (D.row a s) (T a s)

variable {D}

omit [NeZero d] [NeZero k] in
lemma spectrum.table (h : D.spectrum T) : SpectralTable T :=
  ⟨fun a s => (h a s).support.1,fun a s => (h a s).support.2⟩

omit [NeZero d] [NeZero k] in
lemma spectrum.boundary (h : D.spectrum T) (a s : ℕ) (ha : a = 0 ∨ k ≤ a ∨ s = 0)
    {z : ℂ} (hz : RegularPoint z) : tableMeans T a s z = 0 := by
  change Fusion.read z _ = 0
  rw [← (h a s).mean hz,D.trivial a s ha,tangent]
  erw [deriv_const, Matrix.mul_zero, ntr_zero, mul_zero]

omit [NeZero k] in
theorem spectrum.interior (h : D.spectrum T) (i : RowIndex k) (u y : ℝ)
    (hy : 0 < y) (hy' : y < 1/2) :
    RealPair (D.rows i) ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I) :=
  (h _ _).paired u y hy hy'

end PhysicalFamily
end Slots
end Kpz.ThermalDefect
