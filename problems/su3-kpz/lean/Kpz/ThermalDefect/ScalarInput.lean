import Kpz.ThermalDefect.ResponseStar

/-!
# Scalar phases and centring

Multiplying a row by a scalar changes its logarithmic displacement by
a scalar matrix. This change survives in a comparison of the two means
at fusion, but disappears from each separately centred perturbation.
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

variable {U : ℂ → Term ι d} {D : ℂ → Term κ d} {w : ℂ}


variable {a : ℝ → ℂ}

def scalarInput (ι : Type) [DecidableEq ι] (d : ℕ) (a : ℝ → ℂ) (t : ℝ) : Term ι d :=
  a t • 1

omit [NeZero d] in
lemma scalar_smooth (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    (ha : ContDiff ℝ ∞ a) : Smooth (scalarInput ι d a) :=
  ha.smul contDiff_const

lemma scalar_coefficient (ι : Type) [Fintype ι] [DecidableEq ι] (Q : RationalSquare V)
    (ha : ContDiff ℝ ∞ a) (hn : n < m) :
    coefficient Q m (scalarInput ι d a) n = iteratedDeriv n a 0 • 1 := by
  have hu (t : ℝ) : Probe.moved Q (0:Fin m) m (scalarInput ι d a) t =
      a t • 1 := by
    rw [Probe.moved, scalarInput, Ad, map_smul, map_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul,← eB2_conjTranspose,← map_mul,walk_unit,map_one]
  apply Probe.first_injective (β:=Fin d)
  rw [← moved_eq Q (scalar_smooth ι d ha) hn, funext hu, map_smul, map_one]
  exact iteratedDeriv_smul_const (ha.of_le
    (WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top))).contDiffAt _

def shiftMean (c : Flows) (a : ℝ → ℂ) :=
  ∑ n ∈ c.support, (c n:ℂ) * (Complex.I * iteratedDeriv n a 0)

lemma scalar_response (ι : Type) [Fintype ι] [DecidableEq ι] (Q : RationalSquare V)
    (ha : ContDiff ℝ ∞ a) (hc : width c ≤ m) :
    response Q m (scalarInput ι d a) c = shiftMean c a • 1 := by
  rw [response,shiftMean,Finset.sum_smul,map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := width_le.mp hc n hn
  rw [scalar_coefficient ι Q ha (show n < m by omega),← Complex.coe_smul,
    map_smul, map_smul, map_smul, map_one, mul_smul, mul_smul]

lemma shifted_response (Q : RationalSquare V) (hf : Smooth F)
    (ha : ContDiff ℝ ∞ a) (hc : width c ≤ m) :
    response Q m (fun t => F t + scalarInput ι d a t) c =
      response Q m F c + shiftMean c a • 1 := by
  rw [response_add Q m c hf (scalar_smooth ι d ha),scalar_response ι Q ha hc]

lemma centre_plus [Nonempty ι] (X : Term ι d) (b : ℂ) :
    centred (X + b • 1) = centred X := by
  rw [centred,centred, ntr_add, ntr_smul,ntr_one,mul_one,add_smul,add_sub_add_right_eq_sub]

end Kpz.ThermalDefect
