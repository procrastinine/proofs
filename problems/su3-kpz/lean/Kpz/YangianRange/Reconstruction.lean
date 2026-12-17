import Kpz.YangianRange.Projected
import Kpz.ThermalVertex.SiteAlgebra

/-!
# Removing the last site modulo a submodule

Suppose a space of matrices is closed under multiplication on both
sides by matrices at one site. If all commutators with that spin lie
in the space, the part traceless at the site also lies in the space.
This uses only the one-site reconstruction formula of irreducibility.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalVertex

variable {i : Fin L} {X : Obs d L}

omit [NeZero d] in
lemma local_central (hx : ∀ a, adM (loc i (V.T a)) X = 0) :
    (siteMU i).Comm X := by
  intro a b
  apply slice_ext i
  intro x y
  obtain ⟨z,hz⟩ := V.irred (sliceAt i x y X) (by
    intro c
    rw [← slice_r,← slice_l,show loc i (V.T c) * X = X * loc i (V.T c) from sub_eq_zero.mp (hx c)])
  rw [siteMU_E,slice_l,slice_r,hz,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

def sliceL (i : Fin L) (x y : Cfg d L) : Obs d L →ₗ[ℂ] One d where
  toFun := sliceAt i x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero d] in
lemma sliceL_apply (i : Fin L) (x y : Cfg d L) (X : Obs d L) :
    sliceL i x y X = sliceAt i x y X := rfl

omit [NeZero d] in
lemma sliceL_sandwich (i : Fin L) (x y : Cfg d L) (P Q : One d) (X : Obs d L) :
    sliceL i x y (loc i P * X * loc i Q) = P * sliceL i x y X * Q := by
  rw [sliceL_apply,slice_r,slice_l,sliceL_apply]

omit [NeZero d] in
lemma sliceL_ad (i : Fin L) (x y : Cfg d L) (P : One d) (X : Obs d L) :
    sliceL i x y (adM (loc i P) X) = adM P (sliceL i x y X) := by
  rw [ad_apply,map_sub,sliceL_apply,sliceL_apply,slice_r,slice_l]
  rfl

theorem occupied_mem (S : Submodule ℂ (Obs d L))
    (hs : ∀ Y ∈ S, ∀ P Q : One d, loc i P * Y * loc i Q ∈ S)
    (hx : ∀ a, adM (loc i (V.T a)) X ∈ S) : occupied i X ∈ S := by
  obtain ⟨c,hc⟩ := reconstruct V
  let Y := ∑ a, ∑ b, ∑ p : Fin N × Fin d × Fin d,
    c a b p • (loc i (unit a p.2.1) * adM (loc i (V.T p.1)) X * loc i (unit p.2.2 b))
  have hy : Y ∈ S :=
    S.sum_mem fun a _ => S.sum_mem fun b _ => S.sum_mem fun p _ =>
      S.smul_mem _ (hs _ (hx p.1) _ _)
  have he (x y : Cfg d L) :
      sliceL i x y (X-Y) = ntr (sliceL i x y X) • (1 : One d) := by
    simp only [Y,map_sub,map_sum,map_smul,sliceL_sandwich,sliceL_ad,← hc]
    abel
  have hxy : (siteMU i).Comm (X-Y) := by
    intro a b
    apply slice_ext i
    intro x y
    rw [siteMU_E,slice_l,slice_r,← sliceL_apply,he,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
  have hz : (siteMU i).ptr Y ∈ S := by
    rw [MU.ptr]
    exact S.smul_mem _ (S.sum_mem fun _ _ => S.sum_mem fun _ _ => hs _ hy _ _)
  have eq := MU.ptr_of_comm _ hxy
  rw [MU.ptr_sub] at eq
  rw [occupied_apply,show X - (siteMU i).ptr X = Y - (siteMU i).ptr Y by
    rw [← sub_eq_zero,show X - (siteMU i).ptr X - (Y - (siteMU i).ptr Y) =
      (X-Y)-((siteMU i).ptr X - (siteMU i).ptr Y) by abel,eq,sub_self]]
  exact S.sub_mem hy hz

end Kpz.Yangian.Range
