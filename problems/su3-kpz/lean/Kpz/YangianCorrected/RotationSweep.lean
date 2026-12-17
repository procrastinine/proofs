import Kpz.YangianCorrected.RotationUnits
import Kpz.YangianCorrected.RotationComposition

/-!
# The analytic sweep

The memory length can change from one site to the next, so we can
restart the sweep at any set of cuts. An ordered product of interval quotients specializes to the same
unitary as the physical row. Every prefix conserves the total spin
and commutes with all later sites.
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

def sweepAt (d : ℕ → ℕ) (l : ℕ) : ℕ → (PairM (SymIdx 2 s) α)ˣ
  | 0 => 1
  | n+1 => if l ≤ n then U.unitAt hb hz (max l (n-d n)) (n+1) *
      ((U.unitAt hb hz (max l (n-d n)) n)⁻¹ * sweepAt d l n) else 1

lemma sweep_empty (d : ℕ → ℕ) (l : ℕ) : U.sweepAt hb hz d l l = 1 := by
  cases l <;> simp [sweepAt]

lemma sweep_step (d : ℕ → ℕ) (hl : l ≤ n) :
    U.sweepAt hb hz d l (n+1) = U.unitAt hb hz (max l (n-d n)) (n+1) *
      ((U.unitAt hb hz (max l (n-d n)) n)⁻¹ * U.sweepAt hb hz d l n) := by
  rw [sweepAt,ite_eq_left hl]

lemma unit_real {u : ℝ} (hu : |u| ≤ 1/2) (hu' : ‖(u:ℂ)‖ < b) (l n : ℕ) :
    U.unitAt hb hu' l n = Unitary.toUnits (U.realRows hu l n) := by
  apply Units.ext
  rfl

lemma sweep_real {u : ℝ} (hu : |u| ≤ 1/2) (hu' : ‖(u:ℂ)‖ < b)
    (d : ℕ) (hl : l ≤ n) :
    U.sweepAt hb hu' (fun _ => d) l n =
      Unitary.toUnits (Window.row (Window.truncate (U.realRows hu) d) l n) := by
  induction n,hl using Nat.le_induction with
  | base => rw [sweep_empty,Window.row,Window.product_empty _ le_rfl,map_one]
  | succ n hl ih =>
    rw [U.sweep_step hb hu' (fun _ => d) hl,Window.row_step _ hl,ih,
      Window.truncate,Window.quotient,map_mul,map_mul,map_inv,← mul_assoc,
      U.unit_real hb hu hu',U.unit_real hb hu hu']

lemma sweep_fixed (h : F.Tested t r) (d : ℕ → ℕ) (hl : l ≤ n) (hj : j < l ∨ n ≤ j) :
    act (U.sweepAt hb hz d l n) (F.siteField s j) = F.siteField s j := by
  induction n,hl using Nat.le_induction with
  | base => rw [U.sweep_empty,act_one]
  | succ n hl ih =>
    have he := U.unit_fixed hb hz h (show j < max l (n-d n) ∨ n ≤ j by omega)
    have h₁ := U.unit_fixed hb hz h (show j < max l (n-d n) ∨ n+1 ≤ j by omega)
    rw [U.sweep_step hb hz d hl,act_mul,h₁,act_mul]
    have hv : act (U.unitAt hb hz (max l (n-d n)) n)⁻¹ (F.siteField s j) =
        F.siteField s j := by
      conv_lhs => rw [← he,← act_mul,mul_inv_cancel,act_one]
    rw [hv,ih (by omega)]

lemma sweep_spin (h : F.Tested t r) (d : ℕ → ℕ) (hl : l ≤ n) :
    Conserves (U.sweepAt hb hz d l n) (jointAux α s) (F.field s l n) := by
  induction n,hl using Nat.le_induction with
  | base => rw [U.sweep_empty,Conserves,act_one]
  | succ n hl ih =>
    have h₀ := U.unit_extends hb hz h (l:=l) (m:=max l (n-d n)) (k:=n)
      (n:=n+1) (by omega) (by omega) (by omega)
    have h₁ := U.unit_extends hb hz h (l:=l) (m:=max l (n-d n)) (k:=n+1)
      (n:=n+1) (by omega) (by omega) (by omega)
    have h₂ := F.extend_spin ih (fun _ hj => U.sweep_fixed hb hz h d hl hj)
      le_rfl hl (by omega : n ≤ n+1)
    rw [U.sweep_step hb hz d hl,Conserves,act_mul,show act _ _ = _ from h₁,act_mul,
      show act _ _ = _ from h₀.swap,show act _ _ = _ from h₂]

def geo (L : ℕ) (K : ℝ) (z : ℂ) (n : ℕ) :=
  Real.exp (4 * growthRate (budget L K) * ‖z‖ * n)

lemma geo_one (L : ℕ) (K : ℝ) (z : ℂ) (n : ℕ) : 1 ≤ geo L K z n := by
  have hg := growthRate_pos (budget L K)
  exact Real.one_le_exp (by positivity)

lemma geo_mono (L : ℕ) (K : ℝ) (z : ℂ) (h : m ≤ n) :
    geo L K z m ≤ geo L K z n := by
  have hg := growthRate_pos (budget L K)
  unfold geo
  gcongr

lemma sweep_bounded (d : ℕ → ℕ) (hl : l ≤ n) :
    Rotation.Bounded (U.sweepAt hb hz d l n) (geo L K z (n-l)) := by
  induction n,hl using Nat.le_induction with
  | base => simp [sweep_empty,geo,Rotation.Bounded]
  | succ n hl ih =>
    have hh := (U.unit_growth hb hz (max l (n-d n)) (n+1)).mul
      ((U.unit_growth hb hz (max l (n-d n)) n).inv.mul ih)
    rw [U.sweep_step hb hz d hl]
    refine Eq.mp (congrArg (Rotation.Bounded _) ?_) hh
    unfold geo
    rw [← Real.exp_add,← Real.exp_add,show n+1-l=n-l+1 by omega,Nat.cast_add_one]
    congr 1
    ring

lemma truncated_bounded (d : ℕ → ℕ) (hl : l ≤ n) {N : ℕ} (hn : n-l ≤ N) :
    Rotation.Bounded ((U.unitAt hb hz (max l (n-d n)) n)⁻¹ * U.sweepAt hb hz d l n)
      (2*geo L K z N) := by
  have hh := (U.unit_bounded hb hz (max l (n-d n)) n).inv.mul (U.sweep_bounded hb hz d hl)
  exact ⟨hh.1.trans (mul_le_mul_of_nonneg_left (geo_mono L K z hn) (by norm_num)),
    hh.2.trans (mul_le_mul_of_nonneg_left (geo_mono L K z hn) (by norm_num))⟩

end Intervals

end Cartesian.Family
end Kpz.Yangian.Corrected


