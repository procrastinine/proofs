import Kpz.YangianCorrected.RotationField

/-!
# Invertible interval matrices on the common disc
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
variable [Nonempty α] {b : ℝ} {z : ℂ}

namespace Intervals

variable (U : F.Intervals t L K p s) (hb : Disc (budget L K) b) (hz : ‖z‖ < b)
  {j d : ℕ}

include hb hz in
lemma invertible_at (m n : ℕ) : IsUnit (U.value m n z) := by
  by_cases he : m < n ∧ n-m ≤ L
  · exact (near_inverse (hb.near (U.valid m n he.1 he.2) hz)).1
  rw [U.elsewhere _ _ he]
  exact isUnit_one

def unitAt (m n : ℕ) := (U.invertible_at hb hz m n).unit

lemma unit_value (m n : ℕ) :
    (U.unitAt hb hz m n : PairM (SymIdx 2 s) α) = U.value m n z := rfl

lemma unit_valid (hm : m < n) (hn : n-m ≤ L) :
    U.unitAt hb hz m n = hb.operator (U.valid m n hm hn) hz := by
  apply Units.ext
  rfl

lemma unit_empty (m : ℕ) : U.unitAt hb hz m m = 1 := by
  apply Units.ext
  rw [unit_value,U.elsewhere _ _ (by simp),Units.val_one]

lemma unit_bounded (m n : ℕ) : Rotation.Bounded (U.unitAt hb hz m n) 2 := by
  by_cases he : m < n ∧ n-m ≤ L
  · rw [U.unit_valid hb hz he.1 he.2]
    exact hb.bounded _ hz
  have h₁ : U.unitAt hb hz m n = 1 := Units.ext (U.elsewhere _ _ he z)
  rw [h₁]
  norm_num [Rotation.Bounded]

lemma unit_growth (m n : ℕ) :
    Rotation.Bounded (U.unitAt hb hz m n)
      (Real.exp (2 * growthRate (budget L K) * ‖z‖)) := by
  by_cases he : m < n ∧ n-m ≤ L
  · rw [U.unit_valid hb hz he.1 he.2]
    exact hb.exponential _ hz
  have h₁ : U.unitAt hb hz m n = 1 := Units.ext (U.elsewhere _ _ he z)
  have hg := growthRate_pos (budget L K)
  rw [h₁]
  simpa [Rotation.Bounded] using
    (Real.one_le_exp (show 0 ≤ 2 * growthRate (budget L K) * ‖z‖ by positivity))

lemma unit_fixed (h : F.Tested t r) (hj : j < m ∨ n ≤ j) :
    act (U.unitAt hb hz m n) (F.siteField s j) = F.siteField s j :=
  act_fixed (fun i => U.passive h (F.away_field t hj i) (hz.le.trans hb.small))

lemma unit_spin (h : F.Tested t r) (m n : ℕ) :
    Conserves (U.unitAt hb hz m n) (jointAux α s) (F.field s m n) := by
  rw [field_eq]
  exact act_fixed (U.rotates h m n (hz.le.trans hb.small))

lemma unit_extends (h : F.Tested t r) (hl : l ≤ m) (hm : m ≤ k) (hk : k ≤ n) :
    Conserves (U.unitAt hb hz m k) (jointAux α s) (F.field s l n) :=
  F.extend_spin (U.unit_spin hb hz h m k) (fun _ hj => U.unit_fixed hb hz h hj)
    hl hm hk

lemma unit_discrepancy (h : F.Tested t r) (hw : F.Windows t L K)
    (hp : 0 < p) (hm : m ≤ n) (hn : n-m ≤ L) (hz' : ‖z‖ ≤ b/2) :
    ‖discrepancy s (jointAux α s) (F.field s m n) (U.unitAt hb hz m n) z‖ ≤
      800*(fieldCost L K)^2 / s := by
  rcases hm.eq_or_lt with rfl|hm
  · rw [U.unit_empty,field_empty,discrepancy_one,norm_zero]
    positivity
  have hh := h.solution hm.le (fun _ => 1)
  rw [F.parameter_eq,← F.basis_Q] at hh
  rw [U.unit_valid hb hz hm hn,field_eq]
  exact hb.discrepancy_le (U.valid m n hm hn) hh (h.selfadjoint m n)
    (fieldCost_one ..) (hw m n hm.le hn).Q_norm (Z_norm (hw m n hm.le hn)) hp hz'

end Intervals

end Cartesian.Family
end Kpz.Yangian.Corrected

