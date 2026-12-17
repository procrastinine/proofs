import Kpz.ModeExclusion.FluxBudget
import Kpz.ModeExclusion.ScalarBlock

/-! # Time evolution of differences between two scalar pulses -/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

variable (u : ℝ)

def segment (k m : ℕ) : Hs d := ∑ j ∈ range m,increment hS R ha₁ ha u (k+j:ℕ)

def fluxSum (G : Gate ι d) (k m : ℕ) : Hs d := ∑ j ∈ range m,change G (k+j:ℕ)

lemma scalar_difference (hP : S.h = swapM) (x k : ℕ) (t : ℝ) :
    let G := R.realGate S hS ha.le ha₁ u
    let V := increment hS R ha₁ ha u
    HasDerivAt (fun r => (swapBond d).U r ((2:ℂ) • (V x - V (k+x:ℕ))))
      ((swapBond d).U t (change G x - change G (k+x:ℕ))) t := by
  intro G V
  induction k with
  | zero =>
    simp only [zero_add,sub_self,smul_zero,map_zero]
    exact hasDerivAt_const t _
  | succ k ih =>
    have h := ih.fun_add (hasDerivAt_scalar hS R ha₁ ha hP u (k+x:ℕ) t)
    simp only [Nat.succ_add,Nat.cast_succ]
    simpa only [V,G,←map_add,←smul_add,sub_add_sub_cancel] using h

lemma segment_difference (hP : S.h = swapM) (k m : ℕ) (t : ℝ) :
    let G := R.realGate S hS ha.le ha₁ u
    let V := segment hS R ha₁ ha u
    HasDerivAt (fun r => (swapBond d).U r ((2:ℂ) • (V 0 m - V k m)))
      ((swapBond d).U t (fluxSum G 0 m - fluxSum G k m)) t := by
  intro G V
  induction m with
  | zero =>
    simp only [V,segment,fluxSum,range_zero,sum_empty,sub_self,smul_zero,map_zero]
    exact hasDerivAt_const t _
  | succ m ih =>
    have h := ih.fun_add (scalar_difference hS R ha₁ ha u hP m k t)
    simpa only [V,G,segment,fluxSum,←map_add,←smul_add,sum_range_succ,zero_add,
      add_sub_add_comm] using h

theorem interval_difference (hP : S.h = swapM) (k m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let w := readScale a s u
    let V := segment hS R ha₁ ha u
    ‖((swapBond d).U t (V 0 m) - V 0 m) -
      ((swapBond d).U t (V k m) - V k m)‖ ≤ ‖w‖ * (2*(2+‖w‖)) * t := by
  intro w V
  let G := R.realGate S hS ha.le ha₁ u
  let B := ‖w‖ * (2*(2+‖w‖))
  let X := (2:ℂ) • (V 0 m - V k m)
  let F := fluxSum G 0 m - fluxSum G k m
  have hf : ∀ r ∈ Set.Icc (0:ℝ) t, HasDerivWithinAt (fun r => (swapBond d).U r X)
      ((swapBond d).U r F) (Set.Icc 0 t) r :=
    fun r _ => (segment_difference hS R ha₁ ha u hP k m r).hasDerivWithinAt
  have hb (r : ℝ) (_ : r ∈ Set.Ico (0:ℝ) t) : ‖(swapBond d).U r F‖ ≤ 2*B := by
    rw [Bond.norm_U,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (Train.change_sum hS R ha₁ ha hP u m 0) (Train.change_sum hS R ha₁ ha hP u m k))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hb t ⟨ht,le_rfl⟩
  dsimp only [X] at h
  rw [sub_zero,Bond.U_zero,map_smul,map_sub,←smul_sub,norm_smul,show ‖(2:ℂ)‖ = 2 by norm_num,
    sub_sub_sub_comm,mul_assoc] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0:ℝ) < 2)

end Kpz.ModeExclusion.Microscopic
