import Kpz.ThermalDefect.SiteLaw
import Kpz.ThermalState.FusionSpectralAtoms

/-!
# A thermal probe from two-site spectral data

The phase normalization is fixed by the coordinate chart. The train
itself does not require choosing a vertex of the graph as the origin.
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

open Kpz.ThermalState.Fusion
variable {I J : Type*} [Fintype I] [Fintype J] {A : LaxFamily.Rep G ι}
    {P : PairSpectrum A V J} {C : Coordinates J I}


namespace Channel

omit [Fintype J] in
lemma unit (C : Coordinates J I) (u : ℝ) (j : J) :
    star (C.raw u j) * C.raw u j = 1 := by
  rw [Coordinates.raw,Complex.star_def,map_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun n hn =>
    phase_unit (sub_ne_zero.mpr (C.gap j i n (Finset.mem_range.mp hn))) u

omit [NeZero d] in
lemma raw_ratio {B : LaxFamily.Rep G κ} {P : PairSpectrum A B J} (h : C.Matches P) (u : ℝ) : P.Ratio u (C.raw u) := by
  intro j k he
  have e := (h.phases j).ratios u he
  rw [Coordinates.labels,Coordinates.labels,div_mul_eq_mul_div (C.raw u j),div_mul_eq_mul_div (C.raw u k)] at e
  exact (div_left_inj₀ (C.raw_ne u j)).mp e

omit [Fintype J] in
lemma raw_continuous (h : Phases C) (j : J) : Continuous (fun u => C.raw u j) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he := (h.regular (Or.inr (real_inside x)) j).2.continuousAt
  exact he.comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt

omit [NeZero d] in
lemma holomorphic (h : Phases C) (P : PairSpectrum A V J) :
    ThermalDefect.Holomorphic (spectralGate P C) where
  analytic z hz := by
    unfold spectralGate PairSpectrum.op
    apply Finset.analyticAt_fun_sum
    exact fun j _ => (h.regular (Or.inr hz) j).2.smul analyticAt_const
  unit _ hz := h.unit P (Or.inr hz)

omit [NeZero d] in
def gate (P : PairSpectrum A V J) (C : Coordinates J I) (u : ℝ) : Gate ι d where
  R := P.op (C.raw u)
  unit_left := (P.op_unitary (unit C u)).1
  unit_right := (P.op_unitary (unit C u)).2

variable [Nonempty ι]

theorem probe (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C) :
    ProbeGate Q (spectralGate P C) where
  toHolomorphic := holomorphic hp P
  real x := by
    refine ⟨gate P C x, rfl,
      shift_smooth (holomorphic hp P).analytic (real_inside x), ?_, ?_⟩
    · intro t
      rw [displaced,← Complex.ofReal_sub]
      exact (gate P C (x-t)).unit_left
    · intro z
      have he := P.yang_baxter P Q.S.pair (raw_continuous hp) (raw_continuous hp)
        Q.labels.continuous (raw_ratio h) (raw_ratio h) Q.labels.ratios x z 0
      rw [displaced, ← Complex.ofReal_sub]
      rw [sub_zero, sub_zero] at he
      exact he

def row (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C) : SpectralRow Q where
  Aux := ι
  U := spectralGate P C
  gate := probe Q h hp

theorem mean (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C) (u t : ℝ) :
    Complex.I * phaseMean ((row Q h hp).realBeam u) t =
    read ((u:ℂ)-t) (spectralAtoms P C) :=
  hp.trace P (Or.inr (shift_inside (real_inside u) t))

end Channel
end Kpz.ThermalDefect
