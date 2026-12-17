import Kpz.ThermalPressure.Rectangles
import Kpz.ThermalPressure.Affine
import Kpz.ThermalHierarchy.LineCurvature
import Kpz.ThermalHierarchy.Secant

/-!
# A potential on each finite space of interaction coefficients

The cell size is fixed throughout the coefficient space, independently of
the base point, slope and temperature. The sign is chosen so that the
negative of the time coefficient is convex.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


open Set
namespace Kpz.ThermalPressure
open Kpz.ThermalDefect.Slots


def coefficients (m : ℕ) : Submodule ℝ Flows :=
  Finsupp.supported ℝ ℝ {j : ℕ | j+2 < m}

abbrev Coeff (m : ℕ) := ↥(coefficients m)

lemma mem_coefficients {c : Flows} :
    c ∈ coefficients m ↔ Periodic.width c + 1 ≤ m := by
  have hm := NeZero.pos m
  rw [coefficients,Finsupp.mem_supported]
  constructor
  · intro h
    suffices Periodic.width c ≤ m-1 by omega
    apply Periodic.width_le.mpr
    intro n hn
    have he : n+2 < m := h hn
    omega
  · intro hc n hn
    have he := Periodic.width_le.mp le_rfl n (show n ∈ c.support from hn)
    change n+2 < m
    omega

lemma fits (x : Coeff m) : Periodic.width x.val + 1 ≤ m :=
  mem_coefficients.mp x.property

def affine (Q : RationalSquare V) (x y : Coeff m) : Line Q m :=
  ⟨x.val,y.val,fits x,fits y⟩

def potential (site : RowIndex k) (Q : RationalSquare V) (b : ℂ) (x : Coeff m) :=
  -fullSpeed site Q b (fits x)

lemma potential_line (site : RowIndex k) (Q : RationalSquare V) (b : ℂ) (x y : Coeff m) :
    (fun t : ℝ => potential site Q b (x+t • y)) = -speed site (affine Q x y) b :=
  funext fun t => congrArg Neg.neg (full_speed_line site (affine Q x y) b t (fits (x+t • y)))

lemma potential_ray (site : RowIndex k) (Q : RationalSquare V) (b : ℂ) (y : Coeff m) :
    (fun t : ℝ => potential site Q b (t • y)) = -speed site (affine Q 0 y) b := by
  simpa using potential_line site Q b 0 y

lemma potential_zero (site : RowIndex k) (Q : RationalSquare V) (b : ℂ) :
    potential site Q b (0 : Coeff m) = 0 := by
  have he := congrFun (potential_ray site Q b (0 : Coeff m)) 0
  simpa only [zero_smul,Pi.neg_apply,speed_scale
    (show (affine Q (0 : Coeff m) 0).a = 0 from rfl),zero_mul,neg_zero] using he

variable {F : PhysicalFamily Q site} {A : ∀ i, Rep G (F.rows i).Aux}

theorem rectangular_potential (h : ∀ i, Chart (F.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i))
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (m : ℕ) [NeZero m] : CutPotential (potential (m:=m) site Q b) := by
  refine CutPotential.of_curvature (potential_zero _ _ _) ?_ ?_
  · intro x y
    rw [potential_line]
    exact fun t _ => (speed_analytic _ _ _ t).neg
  · intro y hy x t
    have hne : (affine Q x y).b ≠ 0 := fun he => hy (Subtype.ext he)
    rw [potential_line]
    have hd : deriv (-speed site (affine Q x y) b) = -deriv (speed site (affine Q x y) b) :=
      funext fun _ => deriv.neg
    rw [hd,deriv.neg]
    exact neg_pos.mpr (rectangular_curvature h g ht _ hne t).2

end Kpz.ThermalPressure
