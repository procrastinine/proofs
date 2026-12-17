import Kpz.YangianCorrected.PairApproximation

/-!
# The unitary real interchange on a common physical system
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


open Doublet

def rational (s t : ℕ) (z : ℂ) := Doublet.intertwiner (sector s t) ((s:ℝ)-t) z

lemma rational_phase (d x : ℝ) (i : ℕ) :
    star (Doublet.phase d (x:ℂ) i) = Doublet.phase d (-(x:ℂ)) i := by
  simp [Doublet.phase,Doublet.step,Doublet.shift]

lemma rational_star (hs : t ≤ s) (x : ℝ) :
    star (rational s t (x:ℂ)) = rational s t (-(x:ℂ)) := by
  simp only [rational,Doublet.intertwiner,star_sum,star_smul,rational_phase,sector_hermitian hs]

lemma rational_mul (hs : 2*t ≤ s) (ht : 0 < t) {z : ℂ} (hz : ‖z‖ ≤ 1/4) :
    rational s t z * rational s t (-z) = 1 := by
  have h : t < s := by omega
  have hd : (t:ℝ) ≤ (s:ℝ)-t := le_sub_iff_add_le.mpr (by exact_mod_cast (by omega : t+t ≤ s))
  have hp := sector_resolution h.le
  rw [rational,rational,Doublet.intertwiner,Doublet.intertwiner,Finset.sum_mul]
  refine Eq.trans ?_ hp.complete
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,sum_eq_single_of_mem i (mem_univ i),smul_mul_assoc,
    mul_smul_comm,hp.orth,ite_eq_left rfl,smul_smul,
    phase_neg (sub_pos.mpr (by exact_mod_cast h)) hd hz (Nat.le_of_lt_succ i.isLt),one_smul]
  intro j _ he
  rw [smul_mul_assoc,mul_smul_comm,hp.orth,ite_eq_right he.symm,smul_zero,smul_zero]

lemma rational_lift (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) (z : ℂ) :
    firstTwo _ _ α (rational s t z) =
      Doublet.intertwiner (panel α s t) ((s:ℝ)-t) z := by
  simp only [rational,Doublet.intertwiner,map_sum,map_smul,panel,Function.comp_apply]

def crossing (α : Type) [Fintype α] [DecidableEq α] (hs : 2*t ≤ s) (ht : 0 < t)
    {x : ℝ} (hx : |x| ≤ 1/4) :
    unitary (PairM (SymIdx 2 s × SymIdx 2 t) α) :=
  ⟨firstTwo _ _ α (rational s t (-(x:ℂ))),by
    have hn : ‖(x:ℂ)‖ ≤ 1/4 := by simpa [Real.norm_eq_abs] using hx
    have he : star (firstTwo _ _ α (rational s t (-(x:ℂ)))) =
        firstTwo _ _ α (rational s t (x:ℂ)) := by
      rw [← rational_star (by omega : t ≤ s),firstTwo,star_auxHom,← star_eq_conjTranspose,star_star]
    constructor
    · rw [he,← map_mul,rational_mul hs ht hn,map_one]
    · have h := rational_mul hs ht (z:=-(x:ℂ)) (by rwa [norm_neg])
      rw [neg_neg] at h
      rw [he,← map_mul,h,map_one]⟩

lemma crossing_defect (hs : 2*t ≤ s) (ht : 0 < t) {x : ℝ} (hx : |x| ≤ 1/4)
    (U : ℂ → PairM (SymIdx 2 s) α) (V : ℂ → PairM (SymIdx 2 t) α) :
    ‖inOrder U V x * crossing α hs ht hx - crossing α hs ht hx * reversed U V x‖ =
      ‖Doublet.defect (panel α s t) ((s:ℝ)-t) (inOrder U V) (reversed U V) x‖ := by
  let K := crossing α hs ht hx
  have hk : ((K⁻¹ : unitary _) : PairM (SymIdx 2 s × SymIdx 2 t) α) =
      Doublet.intertwiner (panel α s t) ((s:ℝ)-t) x := by
    change star (firstTwo _ _ α (rational s t (-(x:ℂ)))) = _
    rw [← rational_lift,← rational_star (by omega : t ≤ s),firstTwo,
      star_auxHom,← star_eq_conjTranspose,star_star]
  have hz : (K : PairM (SymIdx 2 s × SymIdx 2 t) α) =
      Doublet.intertwiner (panel α s t) ((s:ℝ)-t) (-(x:ℂ)) := rational_lift _ _ _ _
  change ‖inOrder U V x * (K : PairM (SymIdx 2 s × SymIdx 2 t) α) -
    (K : PairM (SymIdx 2 s × SymIdx 2 t) α) * reversed U V x‖ = _
  rw [Doublet.defect,← hk,← hz,← CStarRing.norm_coe_unitary_mul K⁻¹,mul_sub,
    ← mul_assoc,← mul_assoc,← Submonoid.coe_mul,inv_mul_cancel,Submonoid.coe_one,one_mul]

end Kpz.Yangian.Corrected.Symmetric.Pair

