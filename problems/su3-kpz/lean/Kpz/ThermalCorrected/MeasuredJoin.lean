import Kpz.ThermalCorrected.TransportedSpin
import Kpz.YangianCorrected.WindowConstruction

/-!
# Measuring a spin at a join

The difference between the measured spin and the transported register
spin comes entirely from the join. Its operator norm depends on the
portion of the physical charge that meets the join. The remaining
charge can have arbitrarily large norm.
-/

noncomputable section

open Kpz.ThermalState Kpz.Yangian.Corrected.Window
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {l k n e : ℕ} {ε : ℝ}

variable {U : unitary (M ι)} {T Q V : M ι}

lemma fixed_inverse (h : Commute (U:M ι) Q) : conjugate U⁻¹ Q = Q := by
  calc
    _ = conjugate U⁻¹ (conjugate U Q) := by rw [conjugate_fixed h]
    _ = _ := by rw [← conjugate_comp,inv_mul_cancel]; simp [conjugate]

lemma measured_difference (h : Commute (U:M ι) (Q-V)) :
    ‖Q-conjugate U⁻¹ Q‖ ≤ 2*‖(U:M ι)-1‖*‖V‖ := by
  have he : (U:M ι)*Q-Q*U = ((U:M ι)-1)*V-V*((U:M ι)-1) := by
    have hf := h.eq
    rw [mul_sub,sub_mul] at hf
    rw [sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right]
    rw [sub_eq_sub_iff_add_eq_add] at hf ⊢
    exact hf.trans (add_comm _ _)
  rw [change_energy,he]
  exact norm_comm_le _ _

variable {W : Steps (M ι)}

theorem measured (hp : Commute (row W l k : M ι) (T+Q))
    (hs : Commute (row W k n : M ι) Q) :
    carried (row W l n) (T+Q) Q =
      conjugate (row W l k)⁻¹ (T + (Q - conjugate (join W l k n)⁻¹ Q)) := by
  have he : row W l n = row W k n * join W l k n * row W l k := by
    unfold join
    group
  rw [carried,he,_root_.mul_inv_rev,_root_.mul_inv_rev,
    conjugate_comp,conjugate_comp,fixed_inverse hs,← add_sub_assoc]
  have hf : ∀ U : unitary (M ι), ∀ A B : M ι,
      conjugate U (A-B) = conjugate U A - conjugate U B := by
    intro U A B
    simp only [conjugate,mul_sub,sub_mul]
  rw [hf,fixed_inverse hp]

theorem measured_bound {Y : Steps (M ι)} {b : ℝ}
    (hw : Consistent Y e ε) (he : 0 ≤ ε)
    (hj : ∀ m k, m+e=k →
      ‖(Y m (k+e):M ι)-(Y k (k+e):M ι)*Y m k‖ ≤ b)
    (hl : l+e ≤ k) (hk : k+e ≤ n)
    (hf : Commute (join (truncate Y e) l k n : M ι) (Q-V)) :
    ‖Q - conjugate (join (truncate Y e) l k n)⁻¹ Q‖ ≤
      2*(b+(6*(e:ℝ)+3)*ε)*‖V‖ := by
  exact (measured_difference hf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw.join_near_one he hj hl hk) (by norm_num)) (norm_nonneg _))

end Kpz.ThermalTransport.FiniteRow

