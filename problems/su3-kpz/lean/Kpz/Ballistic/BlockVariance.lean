import Kpz.Ballistic.Cross
import Kpz.Ballistic.Recursion

/-!
# A linear variance bound for a centered pass

After centering, the conditional mean is bounded uniformly in the
number of sites. In the recursion for the second moment the cross
term is therefore bounded by a constant times the first block length.
Only the second moment of the block length is needed for the diagonal
term.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]

open Kpz.Rows.Finite
open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {D : ∀ n, Joint α d n}
    {η : Bond d} {β : ℝ} {S : Scale (Z η β)}

lemma Additive.mean_bound (h : Additive R D) (hz : Centered η β S D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖total η β S D n‖ ≤ B := by
  have hs := Renewal.start_summable (law η β S) (h.single_le η β) hz
  refine Renewal.bounded (law η β S) (V:=fun n => ‖total η β S D n‖)
    (total_zero η β S h.1) (fun _ => norm_nonneg _) ?_ hs
  intro n
  rw [h.mean_step]
  exact (norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le_of_le _
    fun j _ => step_cost η β S _ _))

def square (D : ∀ n, Joint α d n) (n : ℕ) := (D n)ᴴ * D n

omit [Nonempty α] in
lemma norm_total (η : Bond d) (β : ℝ) (S : Scale (Z η β)) (D : ∀ n, Joint α d n) (n : ℕ) :
    ‖total η β S D n‖ = (law η β S).u n * ‖contract (freeState η β n) (D n)‖ := by
  rw [total,norm_smul,Complex.norm_real,Real.norm_of_nonneg ((law η β S).upos _).le]

def charge (L : Law) (B C : ℝ) := (L.c+L.K)*C^2 + 2*C*B

lemma charge_nonneg (L : Law) {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) :
    0 ≤ charge L B C := by
  have := L.cpos
  have := L.bound
  unfold charge
  positivity

lemma Additive.block_bound (h : Additive R D) {B : ℝ} (hb : 0 ≤ B)
    (hm : ∀ n, ‖total η β S D n‖ ≤ B) (j k : ℕ) :
    (law η β S).u k * ‖contract (tensor (state η β j) (freeState η β k))
        (square D (j+1+k))‖ ≤
      (↑(j+1:ℕ):ℝ)^2 * charge (law η β S) B ‖D 1‖ + ‖total η β S (square D) k‖ := by
  let L := law η β S
  have ht := sum_square R (state_positive η β j) (state_normalized η β j)
    (freeState_nonnegative η β k) (freeState_normalized η β k) (D (j+1)) (D k)
  have hk := hm k
  rw [norm_total] at hk
  rw [square,h.2,norm_total,square]
  refine (mul_le_mul_of_nonneg_left ht (L.upos k).le).trans ?_
  rw [mul_add,mul_add,mul_left_comm _ (2*_)]
  refine add_le_add ?_ le_rfl
  have hu := h.linear (j+1)
  have hd : (1:ℝ) ≤ ↑(j+1:ℕ) := by norm_cast; omega
  calc
    _ ≤ (L.c+L.K) * (↑(j+1:ℕ)*‖D 1‖)^2 + 2*(↑(j+1:ℕ)*‖D 1‖)*B := by
      have := L.cpos
      have := L.bound
      refine add_le_add (mul_le_mul (L.upper k) (pow_le_pow_left₀ (norm_nonneg _) hu 2)
        (sq_nonneg _) (by positivity)) ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hk
        (mul_nonneg (L.upos k).le (norm_nonneg _)) (by positivity)
    _ ≤ (↑(j+1:ℕ):ℝ)^2 * charge L B ‖D 1‖ := by
      unfold charge
      nlinarith only [mul_le_mul_of_nonneg_right (show (↑(j+1:ℕ):ℝ) ≤ (↑(j+1:ℕ):ℝ)^2 by
        nlinarith) (show 0 ≤ ‖D 1‖ * B by positivity)]

theorem Additive.square_linear (h : Additive R D) (hz : Centered η β S D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖total η β S (square D) n‖ ≤ n * C := by
  obtain ⟨B,hb,hm⟩ := h.mean_bound hz
  let L := law η β S
  let K := charge L B ‖D 1‖
  have hK : 0 ≤ K := charge_nonneg L hb (norm_nonneg _)
  let f (j : ℕ) := L.w j * (↑(j+1:ℕ):ℝ)^2 * K
  have hf : Summable f := (L.length_moment 2).mul_right _
  have hn (j) : 0 ≤ f j := mul_nonneg (mul_nonneg (L.wpos j).le (sq_nonneg _)) hK
  refine ⟨∑' j, f j,tsum_nonneg hn,Renewal.linear L (V:=fun n => ‖total η β S (square D) n‖)
    (total_zero η β S (by simp [square,h.1])) (tsum_nonneg hn) ?_⟩
  intro n
  rw [first]
  refine le_trans ?_ (add_le_add (hf.sum_le_tsum (range (n+1)) (fun j _ => hn j)) le_rfl)
  rw [← sum_add_distrib]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (L.wpos j).le,Real.norm_of_nonneg (L.upos _).le]
  unfold f
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.block_bound hb hm j _) (L.wpos j).le

end Kpz.Ballistic
