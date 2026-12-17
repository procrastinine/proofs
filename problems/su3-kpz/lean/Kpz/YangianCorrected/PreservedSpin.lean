import Kpz.YangianCorrected.TrialSymmetry

/-!
# Exact rotation and locality of the unitary approximation
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

def combinedSpin (s : ℕ) (Q : Cartesian (Mat α)) :=
  fun i : Fin 3 => auxHom _ α (spin s i) + siteHom (SymIdx 2 s) _ (Q i)

lemma combined_basis (s : ℕ) (Q : Cartesian (Mat α)) (a : Axis) :
    Cartesian.basis (combinedSpin s Q) a =
      auxHom _ α (generators (symRep 2 s) a) + siteHom _ _ (Cartesian.basis Q a) := by
  have he : Cartesian.basis (spin s) = generators (symRep 2 s) := basis_cartesian _
  rw [← he]
  cases a <;> simp only [combinedSpin,Cartesian.basis,map_add,map_sub,map_smul,smul_add] <;> abel

lemma commute_basis {A : Type*} [Ring A] [Algebra ℂ A] {Z : A} {Q : Cartesian A}
    (h : ∀ a, Commute (Cartesian.basis Q a) Z) (i : Fin 3) : Commute (Q i) Z := by
  rw [← cartesian_basis Q]
  apply Commute.smul_left
  fin_cases i
  · exact (h .e).add_left (h .f)
  · exact (((h .e).sub_left (h .f)).smul_left Complex.I).neg_left
  · exact h .h

theorem trial_rotates {Q : Cartesian (Mat α)} (hm : Solution (Cartesian.basis Q) j M)
    (p s : ℕ) (z : ℂ) (i : Fin 3) :
    Commute (combinedSpin s Q i) (trial M p s z) := by
  apply commute_basis _ i
  intro a
  rw [combined_basis]
  exact trial_conserves hm _ _ _ _

namespace Approximation

variable {U : ℂ → PairM (SymIdx 2 s) α} {D : ℝ} {p : ℕ} {z : ℂ}

theorem rotates (h : Approximation M p s D U)
    {Q : Cartesian (Mat α)} (hm : Solution (Cartesian.basis Q) j M)
    (hq : ∀ i, (Q i)ᴴ = Q i) (hz : ‖z‖ ≤ 1/2) (i : Fin 3) :
    Commute (combinedSpin s Q i) (U z) := by
  refine h.symmetries z hz _ (trial_rotates hm _ _ _ _) ?_
  have he : star (combinedSpin s Q i) = combinedSpin s Q i := by
    rw [combinedSpin,star_add,star_auxHom,star_siteHom]
    rw [spin_hermitian,hq]
  rw [← commute_star_comm,he]
  exact trial_rotates hm _ _ _ _

theorem passive (h : Approximation M p s D U) (hm : Solution q j M) (hc : Compact q j)
    {Y : Mat α} (hq : ∀ a, Commute Y (q a)) (hj : ∀ a, Commute Y (j a))
    (hz : ‖z‖ ≤ 1/2) : Commute (siteHom (SymIdx 2 s) α Y) (U z) := by
  refine h.symmetries _ hz _ (trial_passive hm hq hj _ _ _) ?_
  rw [← commute_star_comm,star_siteHom]
  exact trial_passive hm (fun a => by apply Commute.star_left; rw [hc.zero]; exact hq _)
    (fun a => by apply Commute.star_left; rw [hc.one]; exact (hj _).neg_right) _ _ _

end Approximation
end Kpz.Yangian.Corrected.Symmetric
