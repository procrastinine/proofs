import Kpz.ThermalFlow.ScalarRegister

/-!
# Reduction of the register renewal equation to the spin channel

Every interval state and every initial marginal is invariant under
the conserved rotations of the cell. The full matrix recurrence
therefore restricts to the line spanned by the measured spin.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α}
    {η : Bond d} {β : ℝ} {R : Gate α d} {v : Fin N → ℝ} {q : One d}
    {U : Fin N → One d}

namespace ScalarRegister
open ScalarBlock

variable (h : ScalarRegister η U v A R) (β : ℝ) (S : Scale (Z η β))

include h

omit [Nonempty α] in
theorem suffix (k : ℕ) :
    Response.suffix η β R (A.act v) k = tailSpin η β R (A.act v) k • A.act v := by
  refine tendsto_nhds_unique (Response.suffix_tendsto η β _ _ k) ?_
  refine ((output_tendsto η β (transmission R (A.act v)) k).smul_const (A.act v)).congr' ?_
  filter_upwards [eventually_ge_atTop k] with r hr
  exact (h.transmit ((RotationInvariant.free η R β r).marginal (by omega : 0+k ≤ r))).symm

theorem tail_bound (k : ℕ) : ‖tailSpin η β R (A.act v) k‖ ≤ 1 := by
  refine le_of_tendsto (output_tendsto η β (transmission R (A.act v)) k).norm ?_
  filter_upwards [eventually_ge_atTop k] with r hr
  exact h.bound ((RotationInvariant.free η R β r).marginal (by omega : 0+k ≤ r))
    (marginal_nonnegative (freeState_nonnegative η β r) (by omega))
    (marginal_normalized (freeState_normalized η β r) (by omega))

theorem incoming (L : Law) (k : ℕ) :
    Response.incoming η β L R (A.act v) k = L.source (piece η β R (A.act v)) k • A.act v := by
  have hs : Summable (fun j => (L.w (j+k):ℂ) * piece η β R (A.act v) (j+k) k) := by
    refine Summable.of_norm_bounded (Response.tail_mass L k).summable fun j => ?_
    rw [norm_mul,Complex.norm_of_nonneg (L.wpos _).le]
    exact mul_le_of_le_one_right (L.wpos _).le (h.piece_bound β _ _ (by omega))
  refine (Response.incoming_sum η β L R (A.act v) k).unique ?_
  refine (hs.hasSum.smul_const (A.act v)).congr_fun (fun j => ?_)
  rw [Response.piece,h.transmit ((interval η R β (j+k)).marginal (by omega : 0+k ≤ j+k+1)),
    mul_smul]
  rfl

theorem tail_equation (k : ℕ) :
    tailSpin η β R (A.act v) k = (law η β S).source (piece η β R (A.act v)) k +
      ∑ j ∈ range (k+1), ((law η β S).physicalWeight (k-j):ℂ) *
        through η β R (A.act v) (k-j-1) * tailSpin η β R (A.act v) j := by
  apply smul_left_injective ℂ h.spin_ne
  dsimp only
  rw [← h.suffix,Response.suffix_recursion η β _ _ S,h.incoming,add_smul,Finset.sum_smul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he : channel R.Ug (state η β (k-j-1)) (A.act v) =
      through η β R (A.act v) (k-j-1) • A.act v :=
    h.transmit (interval η R β _)
  rw [h.suffix,map_smul,he,smul_smul,smul_smul,mul_right_comm]

variable {w D : ℝ} (hg : Gap (law η β S) (through η β R (A.act v)) w D)

theorem solves :
    (renewal (h.through_bound β) hg).Solves
      ((law η β S).source (piece η β R (A.act v))) (tailSpin η β R (A.act v)) := by
  intro k
  rw [h.tail_equation β S k]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => mul_assoc _ _ _)

include hg in
theorem absolute (hw : 0 < w) (hd : 0 < D) :
    Summable (fun n => ‖tailSpin η β R (A.act v) n‖) ∧
      ∑' n, ‖tailSpin η β R (A.act v) n‖ ≤ D * w * (law η β S).c⁻¹ := by
  obtain ⟨hs,hb⟩ := (law η β S).source_bound (h.piece_bound β)
  obtain ⟨hy,ht⟩ := (h.solves β S hg).absolute hw hd hs.norm
  exact ⟨hy,ht.trans (mul_le_mul_of_nonneg_left hb (mul_pos hd hw).le)⟩

end ScalarRegister
end Kpz.ThermalFlow
