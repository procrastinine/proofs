import Kpz.ThermalDefect.Fusion
import Kpz.ThermalState.FusionHessian

/-!
# The rectangular fusion equation and a nonvanishing closed strip

The physical dimension may be the dimension of a cell. The only
assumptions concern finite matrices, the train relation and the
two decompositions of the paired register. In particular no limit,
regularity of a thermodynamic function or positivity in a strip is
an input.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open Kpz.ThermalState.Fusion

variable {d k : ℕ} [NeZero k] {η θ : Bond k}
    {P : RowIndex d → Curve k} {B : ℝ → Field d}

def family (η θ : Bond k) (P : RowIndex d → Curve k) (t : ℝ) : Family d :=
  fun i w => ((P i).row t w).z (affineBond η θ t)

structure Rectangles (η θ : Bond k) (P : RowIndex d → Curve k) (B : ℝ → Field d) : Prop where
  regular : ∀ i z, Jet.Strip.inside z →
    AnalyticAt ℂ (P i).A z ∧ AnalyticAt ℂ (P i).B z
  real : ∀ t i (u : ℝ), ((P i).row t u).inputᴴ = ((P i).row t u).input
  pair : ∀ t i (u y : ℝ), 0 < y → y < 1/2 →
    hermitianPair (affineBond η θ t)
      ((P i).row t ((u:ℂ)+y*Complex.I)) ((P i).row t ((u:ℂ)-y*Complex.I))
  edge : ∀ t i (u : ℝ), diagram (affineBond η θ t)
    (fun j => (P j).row t u) (H i) (V i)
    ((P i).row t ((u:ℂ)+Complex.I/2)) ((P i).row t ((u:ℂ)-Complex.I/2)) (base i)
    (B t i u)

namespace Rectangles

variable (h : Rectangles η θ P B)
include h

theorem equation (t : ℝ) : Equation (family η θ P t) (B t) :=
  fun i u => fusion (h.edge t i u)

lemma positive (t : ℝ) (i : RowIndex d) (u : ℝ) :
    Positive (family η θ P t i u) := Row.pos _ (h.real t i u)

lemma paired (t : ℝ) (i : RowIndex d) (u y : ℝ) (hy : 0 ≤ y) (hs : y ≤ 1/2) :
    family η θ P t i ((u:ℂ)+y*Complex.I) ≠ 0 ∧
    family η θ P t i ((u:ℂ)-y*Complex.I) ≠ 0 := by
  rcases eq_or_lt_of_le hy with rfl | hp
  · simpa using (h.positive t i u).ne
  rcases eq_or_lt_of_le hs with rfl | hl
  · have hu := fusion_nonzero (h.edge t i u) (base_mem i) (fun j => h.real t j u)
    change family η θ P t i ((u:ℂ)+Complex.I/2) ≠ 0 ∧
      family η θ P t i ((u:ℂ)-Complex.I/2) ≠ 0 at hu
    rw [show (((1:ℝ)/2:ℝ):ℂ) * Complex.I = Complex.I/2 by push_cast; ring]
    exact hu
  exact pair_nonzero (h.pair t i u y hp hl)

lemma nonzero (t : ℝ) (i : RowIndex d) (z : ℂ) (hz : Jet.Strip.inside z) :
    family η θ P t i z ≠ 0 := by
  have hu := h.paired t i z.re |z.im| (abs_nonneg _) hz
  rcases le_total 0 z.im with h₁ | h₁
  · rw [abs_of_nonneg h₁,Complex.re_add_im] at hu
    exact hu.1
  · rw [abs_of_nonpos h₁,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,Complex.re_add_im] at hu
    exact hu.2

theorem regular_family : Regular (family η θ P) where
  holomorphic t i z hz := (P i).analytic η θ t (h.regular i z hz).1 (h.regular i z hz).2
  nonzero := h.nonzero
  positive t i u := by
    obtain ⟨x,hx,he⟩ := h.positive t i u
    rw [he]
    exact ⟨hx,rfl⟩

theorem hessian {F G : Field d} (hb : B = line F G) (t : ℝ) :
    edgeValue (second (family η θ P) t) =
      driver (probability (family η θ P t) (line F G t))
        (realPart (second (family η θ P) t)) (curvatureSource (family η θ P) F G t) := by
  subst B
  exact curvature h.regular_family h.equation t

end Rectangles
end Kpz.ThermalDefect
