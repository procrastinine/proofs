import Kpz.ThermalDefect.RectangularCoupling
import Kpz.Profile.ScatterPairTransition
import Kpz.Yangian.PairSpectrum

/-!
# Spectrum and spin selection for a pair of rectangular SU spins

Use the actual highest weights as labels. Distinct labels may have
the same eigenvalue. Neither the splitting nor the spin selection
requires diagonalizing the coupling within any multiplicity space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalDefect.Slots

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a s b m : ℕ}
  [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)

namespace Rectangular

abbrev Index := Label (diagonalAction R.X D.X)

variable (hS : IsDefiningSU S) (ha : a ≤ d) (hb : b ≤ d)

lemma total_spin (c : Fin n) :
    siteL (κ:=κ) (unitScale (R.aux S hS ha)) c +
      siteR (ι:=ι) (unitScale (D.aux S hS hb)) c =
      (↑(Real.sqrt 2):ℂ) • contract (S.V.T c) (diagonalAction R.X D.X) := by
  rw [total,smul_add,← map_smul (auxHom ι κ),← map_smul (siteHom ι κ)]
  rfl

lemma relative_spin (c : Fin n) :
    pairY (unitScale (R.aux S hS ha)) (unitScale (D.aux S hS hb)) c =
      (↑(Real.sqrt 2):ℂ) • contract (S.V.T c) (difference R.X D.X) := by
  rw [relative,smul_sub,← map_smul (auxHom ι κ),← map_smul (siteHom ι κ)]
  rfl

def price (j : Index R D) :=
  amount a s b m (fun i => (j.val i).re) - traceShift d a s b m

lemma interaction (j : Index R D) :
    pairX (unitScale (R.aux S hS ha)) (unitScale (D.aux S hS hb)) *
      P (diagonalAction R.X D.X) j.val =
    (price R D j : ℂ) • P (diagonalAction R.X D.X) j.val := by
  have he := coupled_value R D j
  rw [coupling_eq R D hS ha hb,add_mul,Matrix.smul_mul,one_mul] at he
  rw [price,Complex.ofReal_sub,sub_smul]
  exact eq_sub_of_add_eq he

def spectrum : PairSpectrum (unitScale (R.aux S hS ha)) (unitScale (D.aux S hS hb))
    (Index R D) where
  P j := P (diagonalAction R.X D.X) j.val
  x := price R D
  complete := Sectors.complete (diagonalAction_bracket R.bracket D.bracket)
    (diagonalAction_star R.herm D.herm)
  nonzero := Sectors.nonzero
  herm _ := Columns.herm _
  idem _ := Columns.idem _
  orth _ _ h := Sectors.orth (diagonalAction_star R.herm D.herm)
    (diagonalAction_bracket R.bracket D.bracket) (fun e => h (Subtype.ext e))
  inv j c := by
    rw [total_spin]
    exact (contract_comm (diagonalAction_bracket R.bracket D.bracket)
      (diagonalAction_star R.herm D.herm) _ _).smul_right _
  eig := interaction R D hS ha hb

theorem step_bound {j k : Index R D} (he : (spectrum R D hS ha hb).graph.Adj j k) :
    let w := (fun r => (j.val r).re) - (fun r => (k.val r).re)
    w ⬝ᵥ w ≤ 2 := by
  obtain ⟨_,c,hc⟩ := he
  rw [relative_spin] at hc
  exact contract_distance (diagonalAction_bracket R.bracket D.bracket)
    (diagonalAction_star R.herm D.herm) (difference_bracket R.bracket D.bracket) hc

end Rectangular
end Kpz.ThermalDefect.Slots
