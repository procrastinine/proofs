import Kpz.ThermalDefect.TestAlgebra
import Kpz.ThermalDefect.JetTrace
import Kpz.ThermalDefect.Generator

/-!
# Differentiating a trace decomposition

A family of polynomial gates may fail to be invertible at the centre.
The logarithmic derivatives are needed only up to a common scalar.
Once that scalar is removed, continuity suffices at the missing point.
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


variable {P : ℝ → Term ι d} {R : ℝ → Term κ d} {S : ℝ → Term μ d}
  {G₁ : ℝ → Term μ d} {c₀ : ℂ} {x u p : ℝ}

/-- Negative logarithmic derivative of a gate after removing a scalar
contribution. This formulation also applies on a punctured interval. -/
structure HasRateAt (P F : ℝ → Mat ι) (a : ℂ) (x : ℝ) : Prop where
  unit : IsUnit (P x)
  derivative : HasDerivAt P (-(P x * F x) - a • P x) x

omit [NeZero d] in
lemma rates_mem (hP : HasRateAt P F c₀ x) (hR : HasRateAt R H c₀ x)
    (hS : HasRateAt S G₁ c₀ x) :
    (F x,H x,G₁ x) ∈ testAlgebra P R S := by
  have h := test_sample P R S x
  have hu : IsUnit (P x,R x,S x) :=
    Prod.isUnit_iff.mpr ⟨hP.unit,Prod.isUnit_iff.mpr ⟨hR.unit,hS.unit⟩⟩
  apply solve_left h hu
  have hd := derivative_mem (S:=testAlgebra P R S)
    (Eventually.of_forall (test_sample P R S))
    (hP.derivative.prodMk (hR.derivative.prodMk hS.derivative))
  change -((P x,R x,S x) * (F x,H x,G₁ x)) - c₀ • (P x,R x,S x) ∈ _ at hd
  have hh := (testAlgebra P R S).add_mem hd ((testAlgebra P R S).smul_mem h c₀)
  rw [sub_add_cancel,neg_mem_iff] at hh
  exact hh

omit [NeZero d] in
theorem rates_everywhere (hf : Smooth F) (hh : Smooth H) (hg : Smooth G₁)
    (h : ∀ t, t ≠ u → ∃ a, HasRateAt P F a t ∧ HasRateAt R H a t ∧ HasRateAt S G₁ a t)
    (x : ℝ) : (F x,H x,G₁ x) ∈ testAlgebra P R S := by
  have ho (t) (ht : t ≠ u) : (F t,H t,G₁ t) ∈ testAlgebra P R S := by
    obtain ⟨_,hp,hr,hs⟩ := h t ht
    exact rates_mem hp hr hs
  by_cases hx : x = u
  · subst x
    have hc := hf.continuous.prodMk (hh.continuous.prodMk hg.continuous)
    apply (closed_tests (testAlgebra P R S)).mem_of_tendsto
      ((hc.tendsto u).mono_left (nhdsWithin_le_nhds (s:={u}ᶜ)))
    exact eventually_mem_nhdsWithin.mono fun t ht => ho t ht
  exact ho x hx

omit [NeZero d] in
theorem jets_mem (hf : Smooth F) (hh : Smooth H) (hg : Smooth G₁)
    (h : ∀ t, (F t,H t,G₁ t) ∈ testAlgebra P R S) (n : ℕ) (x : ℝ) :
    (iteratedDeriv n F x,iteratedDeriv n H x,iteratedDeriv n G₁ x) ∈
      testAlgebra P R S := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    have hn : (n:ℕ∞) < ⊤ := ENat.natCast_lt_top _
    have hx := (hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr hn) x).hasDerivAt
    have hy := (hh.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr hn) x).hasDerivAt
    have hz := (hg.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr hn) x).hasDerivAt
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ]
    exact derivative_mem (Eventually.of_forall ih) (hx.prodMk (hy.prodMk hz))

omit [NeZero d] in
theorem TraceSplit.logarithmic {M W T : Beam d} {P : ℝ → Term M.Aux d}
    {R : ℝ → Term W.Aux d} {S : ℝ → Term T.Aux d}
    (hs : TraceSplit P R S p)
    (h : ∀ t, t ≠ u → ∃ a, HasRateAt P M.F a t ∧ HasRateAt R W.F a t ∧ HasRateAt S T.F a t) :
    M.TraceDecomposition W T p :=
  fun _ => hs.apply fun _ => jets_mem M.smooth W.smooth T.smooth
    (rates_everywhere M.smooth W.smooth T.smooth h) _ _

end Kpz.ThermalDefect
