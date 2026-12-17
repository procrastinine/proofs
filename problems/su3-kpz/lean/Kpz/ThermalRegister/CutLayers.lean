import Kpz.ThermalRegister.CutHamiltonian

/-!
# Adding a spectator interaction in the final layer

A ratio of Gibbs weights near one end is insensitive to a bounded
change at the opposite end. Put that change in the last step of the
layer expansion. Its cost depends on its norm, and the estimates at
all earlier radii stay the same.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : ℕ → Matrix ι ι ℂ}
    {A W : Matrix ι ι ℂ} {K J : ℝ}

def lastLayer (H : ℕ → Matrix ι ι ℂ) (n : ℕ) (W : Matrix ι ι ℂ) (r : ℕ) :=
  if r ≤ n then H r else H n + W

lemma append_layer (hh : Layers H A K) (ha : Commute W A)
    (hw : ∀ r, r+1 = n → Commute (H r) W) (hk : K ≤ J) (hj : 2*‖W‖ ≤ J) :
    Layers (lastLayer H n W) A J where
  step r := by
    by_cases hr : r < n
    · rw [lastLayer,lastLayer,ite_eq_left (by omega),ite_eq_left (by omega)]
      exact (hh.step r).trans hk
    rcases (le_of_not_gt hr).eq_or_lt with rfl | hr
    · rw [lastLayer,lastLayer,ite_eq_left le_rfl,ite_eq_right (by omega),
        sub_add_cancel_left,norm_neg]
      exact hj
    rw [lastLayer,lastLayer,ite_eq_right (by omega),ite_eq_right (by omega),sub_self,norm_zero,
      mul_zero]
    exact le_trans (by positivity) hj
  outer r := by
    by_cases hr : r+2 ≤ n
    · rw [lastLayer,lastLayer,ite_eq_left (by omega),ite_eq_left hr]
      exact hh.outer r
    by_cases he : r+1 = n
    · subst n
      rw [lastLayer,lastLayer,ite_eq_left le_rfl,ite_eq_right (by omega),sub_add_cancel_left]
      exact ha.neg_left
    rw [lastLayer,lastLayer,ite_eq_right (by omega),ite_eq_right (by omega),sub_self]
    exact Commute.zero_left _
  inner r := by
    by_cases hr : r+2 ≤ n
    · rw [lastLayer,lastLayer,lastLayer,ite_eq_left (by omega),ite_eq_left (by omega),
        ite_eq_left hr]
      exact hh.inner r
    by_cases he : r+1 = n
    · subst n
      rw [lastLayer,lastLayer,lastLayer,ite_eq_left (by omega),ite_eq_left le_rfl,
        ite_eq_right (by omega),sub_add_cancel_left]
      exact (hw r rfl).neg_right
    have hz : lastLayer H n W (r+1) = lastLayer H n W (r+2) := by
      rw [lastLayer,lastLayer,ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [hz,sub_self]
    exact Commute.zero_right _

end

open Kpz.ThermalState.Amplification

variable [NeZero d] (η : Bond d) (i : Fin (n+1)) (X Y Z : Joint α d (n+1)) (t : ℝ)

def endLayer (t : ℝ) (Z : Joint α d (n+1)) := direct fun _ : Bool => (-t) • Z

omit [NeZero d] in
lemma endLayer_norm {D : ℝ} (hz : ‖Z‖ ≤ D) : ‖endLayer t Z‖ ≤ |t| * D := by
  have hd := (norm_nonneg _).trans hz
  refine direct_norm _ (by positivity) fun _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_neg]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

omit [NeZero d] in
lemma endLayer_corner :
    Commute (endLayer t Z) (corner (1 : Joint α d (n+1))) := by
  rw [endLayer,Commute,SemiconjBy,direct_corner,corner_direct,Matrix.mul_one,Matrix.one_mul]

lemma endLayer_inner (hX : Commute (patch η i X l) Z) (hY : Commute (patch η i Y l) Z) :
    Commute (direct (pair η i X Y t l)) (endLayer t Z) := by
  refine Commute.map ?_ direct
  rw [Commute,SemiconjBy]
  funext b
  simp only [Pi.mul_apply,pair]
  split <;> exact ((Commute.smul_left ‹_› _).smul_right _).eq

lemma endLayer_full :
    imaginary (direct (pair η i X Y t n) + endLayer t Z) 1 (corner (1 : Joint α d (n+1))) =
      corner (relative (free η α n + X + Z) (free η α n + Y + Z) (-t)) := by
  rw [endLayer,← map_add,imaginary_corner,Matrix.mul_one]
  simp only [Pi.add_apply,pair,Bool.false_eq_true,ite_false,ite_true,relative,weight,
    patch_full,free,← smul_add,← smul_neg,neg_smul,one_smul,neg_neg,neg_add]

end Auxiliary
end Kpz.ThermalTransport
