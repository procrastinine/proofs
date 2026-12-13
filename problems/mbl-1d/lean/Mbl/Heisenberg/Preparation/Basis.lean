module

public import Mbl.Heisenberg.Preparation.Columns

/-!
# The local basis and its energy bounds
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

namespace Chart

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {v x y : Sample} {m : Mesh u r}
    {P : CoreProblem u I M J} (C : P.Chart r v) (h : Size u r J)
include h

lemma small (hx : C.Here m x) :
    Small (C.change x) (u^(-(corePower r:ℤ))) (u^(-3:ℤ)) :=
  cylinder_small h (h.dim_le P.left_subset)
    ((C.change_small h hx).trans (h.zle (by have := degree_large r; omega)))

lemma unit (hx : C.Here m x) : C.basis x ∈ unitary (Op I) :=
  (unitary _).mul_mem C.base.unit
    (Collar.unitary_columns (C.small h hx) C.gaps (C.change_adjoint hx.1))

lemma preserves (hx : C.Here m x) : Commute (C.basis x) (totalUp I) := by
  refine C.conserve.mul_left ?_
  obtain ⟨d,hd⟩ := Collar.total_diag I
  have hc := C.change_conserve hx.1
  rw [hd] at hc ⊢
  exact Collar.columns_conserve (C.small h hx) C.gaps hc

lemma diagonal (hx : C.Here m x) :
    coords (C.basis x) (P.matrix x) = realDiag (C.level x) := by
  obtain ⟨E,hE⟩ := Collar.diagonal_columns (C.small h hx) C.gaps (C.change_adjoint hx.1)
  have he : coords (C.basis x) (P.matrix x) = realDiag E := by
    rw [basis,Collar.coords_compose,← C.change_eq,hE]
  have hl : C.level x = E := funext fun i => by
    rw [level,he,realDiag,diagonal_apply_eq,Complex.ofReal_re]
  rw [hl,he]

def eval (h : Size u r J) (hx : C.Here m x) : Frame (P.matrix x) :=
  ⟨C.basis x,C.level x,C.unit h hx,C.diagonal h hx⟩

lemma at_center : C.basis C.center = C.base.U := by
  have hs : Small (C.change C.center) (u^(-(corePower r:ℤ))) (u^(-3:ℤ)) := by
    apply cylinder_small h (h.dim_le P.left_subset)
    rw [change,sub_self,coords,mul_zero,zero_mul,norm_zero]
    exact (h.zpos _).le
  have hd (i : Config I) : Commute (select {i}) (C.change C.center) := by
    rw [change,sub_self,coords,mul_zero,zero_mul]
    exact Commute.zero_right _
  rw [basis,(Collar.columns_identity hs C.gaps hd).1,mul_one]

lemma basis_bound (hx : C.Here m x) (hy : C.Here m y)
    {a : ℝ} (ha : 0 ≤ a) (hh : ∀ z ∈ J, |x z-y z| ≤ a) :
    ‖C.basis x - C.basis y‖ ≤ u^(10*corePower r)*a := by
  rw [basis,basis,← mul_sub,CStarRing.norm_mem_unitary_mul _ C.base.unit]
  refine (columns_lip h (h.dim_le P.left_subset) C.gaps (C.change_small h hx)
    (C.change_small h hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left (C.change_lip h hx hy ha hh) (h.zpos _).le).trans ?_
  rw [← mul_assoc,← zpow_add₀ h.pos.ne',← zpow_natCast u (10*corePower r)]
  exact mul_le_mul_of_nonneg_right (h.zle (by have := degree_large r; omega)) ha

lemma near_reference (hx : C.Here m x) : ‖C.basis x-C.base.U‖ ≤ increment u r := by
  have ht := C.basis_bound h hx (C.here_center m) (width_pos h).le
    (P.nearby hx.1 C.active hx.2)
  rw [C.at_center h,← zpow_natCast u (10*corePower r)] at ht
  exact ht.trans (h.mult (width_pos h).le le_rfl (le_refl (width u r)) (by omega))

lemma small_increment : 2*increment u r ≤ 1/2 := by
  have hm := h.raise (by linarith [h.big] : 4 ≤ u) (by decide : (-1000:ℤ) < 0)
  rw [zpow_zero] at hm
  linarith [increment_le h]

lemma level_bound (hx : C.Here m x) (hy : C.Here m y) (i : Config I) :
    |C.level x i - C.level y i| ≤ u^4 * spread I x y + (u^4)⁻¹ * spread M x y := by
  have hu := (C.eval h hx).near_U (C.eval h hy) C.base (C.near_reference h hx)
    (C.near_reference h hy)
  have hE := (C.eval h hx).change_E (C.eval h hy) (hu.trans (small_increment h)) i
  have hm := P.matrix_spread h hx.1 (P.active_subset hy.1)
    (fun z hz => P.nearby hx.1 hy.1 (hx.same hy) z (P.subset hz))
  rw [spread_add P.disjoint] at hm
  refine hE.trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hl : 4 ≤ u^4 := (show 4 ≤ u by linarith [h.big]).trans (le_self_pow₀ h.one (by decide))
  have hr : 2*u^(-740:ℤ) ≤ (u^4)⁻¹ := by
    simpa only [zpow_neg,zpow_ofNat] using
      h.raise (by linarith [h.big] : 2 ≤ u) (by decide : (-740:ℤ)< -4)
  have hl' : 2+2*u^(-740:ℤ) ≤ u^4 := by linarith [h.zunit (by decide : (-740:ℤ) ≤ 0)]
  exact le_trans (by ring_nf; exact le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_right hl' (spread_nonneg I x y))
      (mul_le_mul_of_nonneg_right hr (spread_nonneg M x y)))

end Chart

end CoreProblem

end Rotation

end Mbl.Heisenberg
