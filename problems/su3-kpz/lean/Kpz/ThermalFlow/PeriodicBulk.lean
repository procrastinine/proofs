import Kpz.YangianRange.FreeTerms
import Kpz.YangianRange.Density
import Kpz.YangianEnergy.ProbeRotation

/-!
# A finite-range bulk interaction on a ring

A density that is a difference of translates sums to zero on every
ring which contains its support. Thus adding end terms to the open
sums leaves the periodic Hamiltonian unchanged, provided the two
densities have the same normalized trace.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block Periodic RootConstruction

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}


variable {n : ℕ}

lemma agree_sites (f g : Obs d m →ₐ[ℂ] Obs d L)
    (h : ∀ i : Fin m, ∀ Y : One d, f (loc i Y) = g (loc i Y)) (X : Obs d m) :
    f X = g X := by
  rw [← Kpz.Setting.complete X,map_sum,map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_smul,map_smul]
  congr 1
  have he (Y : Fin m → One d) (k : ℕ) (hk : k ≤ m) :
      f (tpv (rk k Y)) = g (tpv (rk k Y)) := by
    induction k with
    | zero => rw [tpv_rk_zero,map_one,map_one]
    | succ k ih => rw [tpv_rk_succ Y hk,map_mul,map_mul,h,ih (by omega)]
  have ha := he (fun i => fL (v i)) m le_rfl
  rw [rk_self] at ha
  exact ha

open Fin.NatCast

variable [NeZero L]

lemma suffix_shift (hm : m+1 ≤ L) (i : Fin L) (X : Obs d m) :
    rotation d i (padL d 0 L 1 m X) =
      rotation d (1+i) (padL d 0 L 0 m X) := by
  refine agree_sites
    ((rotation d i).toAlgHom.comp (Density.window d (show 1+m ≤ L by omega)))
    ((rotation d (1+i)).toAlgHom.comp (Density.window d (show 0+m ≤ L by omega))) ?_ X
  intro j Y
  change rotation d i (padL d 0 L 1 m (loc j Y)) =
    rotation d (1+i) (padL d 0 L 0 m (loc j Y))
  let k : Fin L := ⟨j.val,by omega⟩
  have hk : (k+1).val = 1+j.val := by
    have hj := j.isLt
    have hL : 1 < L := by omega
    rw [Fin.val_add,show (1:Fin L).val = 1 from by
      simpa only [Nat.cast_one,Nat.mod_eq_of_lt hL] using (Fin.val_natCast (n:=L) 1),
      Nat.mod_eq_of_lt (by change j.val + 1 < L; omega)]
    exact add_comm j.val 1
  rw [padL_loc (by omega : 1+m ≤ L) 0 j (k+1) hk,
    padL_loc (by omega : 0+m ≤ L) 0 j k (by simp [k])]
  exact (rotate_loc i (k+1) Y).trans
    ((congrArg (fun a => loc a Y) (add_assoc k 1 i)).trans (rotate_loc (1+i) k Y).symm)

/-- Sum of cyclic translates of an interval density. -/
def periodicSum (L : ℕ) [NeZero L] : Obs d m →ₗ[ℂ] Obs d L :=
  ∑ i : Fin L, (rotation d i).toLinearMap.comp (padL d 0 L 0 m)

lemma periodicSum_apply (X : Obs d m) :
    periodicSum L X = ∑ i : Fin L, rotation d i (padL d 0 L 0 m X) := by
  simp only [periodicSum,LinearMap.sum_apply,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply]

theorem Difference.periodic (h : Difference A) (hm : m+1 ≤ L) :
    periodicSum L A = 0 := by
  obtain ⟨X,_,rfl⟩ := h
  rw [coboundary_apply,map_sub,sub_eq_zero,periodicSum_apply,periodicSum_apply]
  refine Fintype.sum_equiv (Equiv.addLeft 1) _ _ fun i => ?_
  rw [suffixPad,prefixPad,pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),
    zero_add,zero_add]
  exact suffix_shift hm i X

theorem periodic_eq {B : Obs d (m+1)} (hz : ntr A = ntr B)
    (he : Ends (fun L => interval A L - interval B L)) (hm : m+1 ≤ L) :
    periodicSum L A = periodicSum L B := by
  have hd : Difference (A-B) := (interval_test (by rw [ntr_sub,hz,sub_self])).mp
    ((he.congr (Eventually.of_forall fun L => (interval_sub A B L).symm)).small)
  exact sub_eq_zero.mp ((map_sub (periodicSum L) A B).symm.trans (hd.periodic hm))

end Kpz.Yangian.Range
