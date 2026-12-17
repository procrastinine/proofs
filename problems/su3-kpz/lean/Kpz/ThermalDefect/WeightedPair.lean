import Kpz.ThermalDefect.Generator

/-!
# A sufficient condition for nonvanishing in the interior of the strip

It suffices for the ordered product at conjugate rapidities to be
unitary in a positive register metric independent of the real centre.
No control of the inverse metric near the edge is required.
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


lemma inverse_map {A : Mat ι} (h : IsUnit A) (L : Mat ι →ₐ[ℂ] Mat κ) :
    Ring.inverse (L A) = L (Ring.inverse A) := by
  calc
    _ = Ring.inverse (L A) * (L A * L (Ring.inverse A)) := by
      rw [← map_mul,Ring.mul_inverse_cancel _ h,map_one,Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ (h.map L),Matrix.one_mul]

def ordered (U : ℂ → Term ι d) (D : ℂ → Term κ d) (z w : ℂ) :=
  gA κ (U z) * gB ι (D w)

def pairPath (U : ℂ → Term ι d) (D : ℂ → Term κ d) (z w : ℂ) (t : ℝ) :=
  ordered U D (z-t) (w-t)

omit [NeZero d] in
lemma pair_generates (hu : Holomorphic U) (hd : Holomorphic D)
    {z : ℂ} (hz : Strip.inside z) (hw : Strip.inside w) :
    Generates (pairPath U D z w) (pairField U D z w) := by
  have he := ((hu.generates hz).map (gA κ)).product ((hd.generates hw).map (gB ι))
  have hi (t : ℝ) := inverse_map (hd.generates hw |>.unit t) (gB ι)
  simp only [hi] at he
  exact he

namespace Beam

omit [NeZero d] in
def transform (X : Beam d) (A B : Mat X.Aux) : Beam d where
  Aux := X.Aux
  F t := auxHom _ _ A * X.F t * auxHom _ _ B
  smooth := (contDiff_const.mul X.smooth).mul contDiff_const

def transform_change (X : Beam d) {A B : Mat X.Aux} (h : A * B = 1) (g : B * A = 1) :
    Change (X.transform A B) X where
  i := A
  j := B
  left := h
  right := g
  action t := by
    have hw : auxHom X.Aux (Fin d) A * X.F t * auxHom _ _ B * auxHom _ _ A =
        auxHom X.Aux (Fin d) A * X.F t := by
      rw [Matrix.mul_assoc,← map_mul,g,map_one,Matrix.mul_one]
    exact hw

end Beam

variable {z : ℂ} {R : SpectralRow Q}

omit [NeZero d] in
theorem RealPair.of_metric (hz : Strip.inside z) (hw : Strip.inside w)
    (A B : Mat (R.Aux × R.Aux)) (ha : A*B = 1) (hb : B*A = 1)
    (hm : ∀ t, (pairPath R.U R.U z w t)ᴴ * auxHom _ (Fin d) (Aᴴ * A) *
      pairPath R.U R.U z w t = auxHom _ _ (Aᴴ * A)) : RealPair R z w := by
  let X := R.pair z w hz hw
  have hu : Generates (pairPath R.U R.U z w) (pairField R.U R.U z w) :=
    pair_generates R.gate.toHolomorphic R.gate.toHolomorphic hz hw
  refine ⟨hz,hw,X.transform A B,?_,⟨X.transform_change ha hb⟩⟩
  have he : auxHom _ (Fin d) A * auxHom _ _ B = 1 := by rw [← map_mul,ha,map_one]
  have ht : auxHom _ (Fin d) B * auxHom _ _ A = 1 := by rw [← map_mul,hb,map_one]
  have hm' (t : ℝ) : (pairPath R.U R.U z w t)ᴴ *
      ((auxHom _ (Fin d) A)ᴴ * auxHom _ _ A) * pairPath R.U R.U z w t =
      (auxHom _ (Fin d) A)ᴴ * auxHom _ _ A := by
    rw [conjTranspose_auxHom,← map_mul]; exact hm t
  have hx := hu.skew_change he ht hm'
  exact hx

end Kpz.ThermalDefect
