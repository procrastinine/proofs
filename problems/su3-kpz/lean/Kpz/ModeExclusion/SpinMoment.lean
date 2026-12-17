import Kpz.ModeExclusion.BlockSpin
import Kpz.Yangian.BoundaryShift
import Kpz.YangianEnergy.CellSpin
import Kpz.ThermalState.Window

/-!
# Trace moments of an interval spin

The decomposition at the last site works at every order,
including for Hermitian spins with a nonzero third moment.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.ThermalState
variable {n k : ℕ}

namespace Interval

def moment (q : Matrix (Fin d) (Fin d) ℂ) (n k : ℕ) : ℂ :=
  ntr (charge (L := n) q ^ k)

lemma next (n : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) :
    charge (L := n+1) q =
      extendLeft (charge (L := n) q) + loc (Fin.last n) q := by
  rw [charge,charge,Fin.sum_univ_castSucc]
  congr 1
  change _ = padL d 0 (n+1) 0 n _
  rw [map_sum]
  exact sum_congr rfl fun i _ => (pad_cast i q).symm

lemma first_pow (X : ChainOp d n) (k : ℕ) :
    extendLeft X ^ k = extendLeft (X ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (Kpz.Experiment.pad_identity (by omega : 0+n ≤ n+1) 0).symm
  | succ k ih =>
    rw [pow_succ,pow_succ,ih,extendLeft,extendLeft,extendLeft,
      padL_mul (by omega : 0+n ≤ n+1)]

omit [NeZero d] in
lemma last_pow (q : Matrix (Fin d) (Fin d) ℂ) (n k : ℕ) :
    loc (Fin.last n) q ^ k = loc (Fin.last n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,loc_one]
  | succ k ih => rw [pow_succ,pow_succ,ih,loc_mul_loc]

lemma step (q : Matrix (Fin d) (Fin d) ℂ) (n k : ℕ) :
    moment q (n+1) k =
      ∑ i ∈ range (k+1), (k.choose i:ℂ) * (moment q n i * ntr (q^(k-i))) := by
  have hp (X : ChainOp d n) : (siteMU (Fin.last n)).Comm (extendLeft X) :=
    pad_before X _ (by simp)
  have hc : Commute (extendLeft (charge (L := n) q)) (loc (Fin.last n) q) :=
    comm_loc_iff _ (hp _) _
  rw [moment,next,hc.add_pow,ntr_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [first_pow,last_pow,← nsmul_eq_mul',← Nat.cast_smul_eq_nsmul ℂ,ntr_smul,ntr_at (hp _)]
  rw [extendLeft,ntr_pad (by omega : 0+n ≤ n+1)]
  rfl

end Interval
end Kpz.ModeExclusion.Microscopic
