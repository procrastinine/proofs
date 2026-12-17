import Kpz.YangianCorrected.DiagonalAction
import Kpz.YangianCorrected.RegisterSymbol
import Kpz.YangianCorrected.RegisterGrowth

/-!
# Simultaneous spin rotations of the analytic interval matrices
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

theorem physical_diagonal (Y : Mat α) (s : ℕ) :
    reduce α s ((register α s).physical Y) = siteHom _ _ Y := by
  change reduce α s (Y ⊗ₖ (1 : Mat (Cfg 2 s))) = _
  rw [reduce_tensor,Matrix.mul_one,symJ_conj_mul]
  rfl

theorem spin_sum (s : ℕ) (a : Axis) :
    reduce α s (∑ i, (register α s).put i (T a)) =
      auxHom _ α (generators (symRep 2 s) a) := by
  rw [sum_slots,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  cases a <;> simp [T,generators,symRep_g,auxHom_apply,sub_kron]
  ext i k
  simp [sub_eq_add_neg]

theorem reduce_diagonal (q : Triple (Mat α)) (s : ℕ) (a : Axis) :
    reduce α s ((register α s).diagonal (T a) (q a)) =
      auxHom _ α (generators (symRep 2 s) a) + siteHom _ _ (q a) := by
  rw [Slots.diagonal,map_add,spin_sum,physical_diagonal]

variable {X : Block (Mat α)} {Y : Mat α}

theorem trial_commutes (h : ∀ i n, Commute ((register α s).diagonal X Y)
      ((register α s).put i (M n))) (p : ℕ) (z : ℂ) :
    Commute (reduce α s ((register α s).diagonal X Y)) (trial M p s z) := by
  refine (projects α s).observed projection_star (compatible α s) (corner α s)
    (Z:=Doublet.fuse (coefficients M s) label (Doublet.order p s) z) ?_
  apply Commute.list_prod_right
  intro Z hZ
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hZ
  refine Commute.sum_right _ _ _ fun n _ => Commute.smul_right ?_ _
  rw [coefficients,physical,Function.comp_apply,dilate,map_smul,map_smul]
  have he := h i n
  rw [Slots.put,place] at he
  exact he.smul_right _

theorem trial_conserves (hm : Solution q j M) (p s : ℕ) (z : ℂ) (a : Axis) :
    Commute (auxHom _ α (generators (symRep 2 s) a) + siteHom _ _ (q a)) (trial M p s z) := by
  rw [← reduce_diagonal]
  exact trial_commutes (fun i n => (register α s).conserved hm n a i) p z

theorem trial_passive (hm : Solution q j M) (hq : ∀ a, Commute Y (q a))
    (hj : ∀ a, Commute Y (j a)) (p s : ℕ) (z : ℂ) :
    Commute (siteHom (SymIdx 2 s) α Y) (trial M p s z) := by
  have he : siteHom (SymIdx 2 s) α Y = reduce α s ((register α s).diagonal 0 Y) := by
    simp only [Slots.diagonal,map_zero,Finset.sum_const_zero,zero_add,physical_diagonal]
  rw [he]
  refine trial_commutes ?_ p z
  intro i n
  have hx : Commute (scalar Y) (M n) := hm.transport hm (fun a => (hq a).eq)
    (fun a => (hj a).eq) n
  simp only [Slots.diagonal,map_zero,Finset.sum_const_zero,zero_add]
  have hc := hx.map ((register α s).put i)
  rw [Slots.put,slot_scalar] at hc
  exact hc

end Kpz.Yangian.Corrected.Symmetric
