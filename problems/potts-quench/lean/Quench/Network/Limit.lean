module

public import Quench.Network.EndMean
public import Quench.FK.NetworkOrder

/-!
# Taking the time mesh to zero while keeping the end rows free
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

variable [Fintype J] [Fintype E] [DecidableEq J]
    (P : Network J E) (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C]

theorem norm_pos (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < norm (P.heat C a t) := by
  unfold norm dotProduct mulVec
  simp only [Pi.one_apply,one_mul,mul_one,dotProduct]
  refine sum_pos (fun i _ => ?_) univ_nonempty
  exact sum_pos' (fun j _ => P.heat_nonneg a ht i j)
    ⟨i,mem_univ _,P.heat_diagonal a ht i⟩

theorem kernel_limit (m : ℕ) :
    Tendsto (fun K : ℕ => P.kernel C (1/K) ^ (m*K)) atTop (𝓝 (P.heat C P.shift m)) := by
  have h := Heat.matrix_limit (P.kernel_zero (C := C)) (P.kernel_deriv (C := C)) 1
  rw [one_smul] at h
  rw [heat,← P.raw_eq,Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul]
  refine (h.pow m).congr fun K => ?_
  rw [← pow_mul,Nat.mul_comm]

end Quench.FK.Network.Slab
end
