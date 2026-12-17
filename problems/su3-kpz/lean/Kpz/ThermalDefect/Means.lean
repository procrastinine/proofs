import Kpz.ThermalDefect.SingleSite
import Kpz.ThermalState.FusionSource

/-!
# The source is a one-site trace difference

A difference of scalar logarithmic derivatives at a single physical
site determines the relative exponential in the fused equation for
every finite combination of charges.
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

variable {J : Type} {L : Line Q m} {P : J → SpectralRow Q}
    {M W T : Beam d} {s r : Finset J} {u : ℝ}

open Kpz.Profile

def phaseMean (M : Beam d) (x : ℝ) := ntr (M.F x)

omit [NeZero d] in
lemma phaseMean_smooth (M : Beam d) : ContDiff ℝ ∞ (phaseMean M) :=
  (meanMap (M.Aux × Fin d)).contDiff.comp M.smooth

def difference (M W : Beam d) (x : ℝ) :=
  Complex.I * (phaseMean M x - phaseMean W x)

omit [NeZero d] in
lemma difference_smooth (M W : Beam d) : ContDiff ℝ ∞ (difference M W) :=
  contDiff_const.mul ((phaseMean_smooth M).sub (phaseMean_smooth W))

omit [NeZero d] in
lemma difference_jet (M W : Beam d) (n : ℕ) :
    iteratedDeriv n (difference M W) 0 =
    Complex.I * (iteratedDeriv n (phaseMean M) 0 - iteratedDeriv n (phaseMean W) 0) := by
  have ha := ((phaseMean_smooth M).of_le
    (WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top))).contDiffAt (x:=0)
  have hb := ((phaseMean_smooth W).of_le
    (WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top))).contDiffAt (x:=0)
  unfold difference
  rw [iteratedDeriv_const_mul, iteratedDeriv_fun_sub ha hb]
  exact ha.sub hb

structure IsSource (M W : Beam d) (u : ℝ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ g u
  real : ∀ v : ℝ, (g v).im = 0
  germ : difference M W =ᶠ[𝓝 0] displaced g u

variable {g : ℂ → ℂ}

omit [NeZero d] in
theorem IsSource.jet (h : IsSource M W u g) (n : ℕ) :
    iteratedDeriv n (difference M W) 0 =
      (((-1:ℝ)^n * (iteratedDeriv n g (u:ℂ)).re : ℝ):ℂ) := by
  have him : (fun t => (difference M W t).im) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h.germ] with t ht
    rw [ht,displaced,← Complex.ofReal_sub,h.real]
  have e : (iteratedDeriv n (difference M W) 0).im = 0 := by
    have hh := (jet_map Complex.imCLM (difference_smooth M W) n 0).symm.trans
      (him.iteratedDeriv_eq n)
    simpa [iteratedDeriv_const] using hh
  apply Complex.ext
  · rw [h.germ.iteratedDeriv_eq n, displaced_jet h.analytic, show (-1:ℂ)^n = (((-1:ℝ)^n:ℝ):ℂ) by simp,
      Complex.coe_smul, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
  · simpa only [Complex.ofReal_im] using e

open ThermalState.Fusion
variable {k : ℕ} {G0 : Family k} {i : RowIndex k}

theorem IsSource.flow (h : IsSource M W u (G0 i)) (Q : RationalSquare V) (hc : width c ≤ m) :
    ntr (response Q m M.F c) - ntr (response Q m W.F c) =
    (ThermalState.Fusion.source G0 c i u : ℂ) := by
  rw [response_trace Q M.smooth hc, response_trace Q W.smooth hc,
    ← Finset.sum_sub_distrib, source_coord, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_mul, ← h.jet n, difference_jet]
  simp only [Complex.real_smul, mul_sub]
  rfl

theorem IsSource.cell (h : IsSource M W u (G0 i)) (L : Line Q m) (t : ℝ) :
    ntr (L.transfer M.F t) - ntr (L.transfer W.F t) =
    (ThermalState.Fusion.source G0 (L.interaction t) i u : ℂ) := by
  rw [Line.transfer,Line.transfer,ntr_add,ntr_add,ntr_smul,ntr_smul,add_sub_add_comm,
    ← mul_sub,h.flow Q (Nat.le_of_succ_le L.base),
    h.flow Q (Nat.le_of_succ_le L.direction),Line.interaction,source_line,line,
    Complex.ofReal_add, Complex.ofReal_mul]

end Kpz.ThermalDefect
