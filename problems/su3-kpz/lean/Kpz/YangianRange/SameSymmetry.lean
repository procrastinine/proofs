import Kpz.YangianRange.TestDescent
import Kpz.Yangian.SitePairing

/-!
# The original Lie image is the full symmetry

After descent the same two-site bond passes the smaller test at
nonzero coefficient. Its on-site symmetry theorem rules out every
additional traceless generator.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Tensor

variable {H : LieAlg n} {W : Rep H (Fin d)} {B : Obs d (m+1)}
    {v : Fin N → ℝ} {w : Fin n → ℝ}

theorem same_symmetry (Q : RationalSquare W) (hi : lieImage V ≤ lieImage W)
    (he : W.act w = V.act v) (hv : V.act v ≠ 0)
    (hb : SpinInvariant W B) (hz : ntr B = 0) (hn : ¬ Ends (interval B))
    (ht : PairTest V (interval B) v) (hs : PairTest W (interval B) w) :
    lieImage V = lieImage W := by
  have hd : 2 ≤ d := by
    by_contra! h
    have : d = 1 := by have := NeZero.ne d; omega
    subst d
    apply hv
    ext i j
    have tr := V.trace_act v
    rw [Matrix.trace,Fin.sum_univ_one] at tr
    fin_cases i
    fin_cases j
    exact tr
  have hy : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  have hu := descend_test Q hi he hv hb hz hn ht hs
  have hh : Invariant V Q.h8 := spin_cfg.mp (restrict_spin hi (spin_cfg.mpr Q.invariant))
  have hσ := (div_pos (mul_pos zero_lt_two G.Cadj_pos) H.Cadj_pos).ne'
  apply le_antisymm hi
  rintro X ⟨a,rfl⟩
  obtain ⟨b,z,hb⟩ := (hu.full_symmetry hd Q.herm hh hy hσ (W.lc a)).mp
    (Q.invariant.onSite_lc a)
  have hn := ntr_eq_zero_of_trace _ (W.trace_lc a)
  rw [hb,ntr_add,ntr_eq_zero_of_trace _ (V.trace_lc b),ntr_smul,ntr_one,mul_one,zero_add] at hn
  rw [hn,zero_smul,add_zero] at hb
  exact ⟨b,hb.symm⟩

end Tensor
end Kpz.Yangian.Range
