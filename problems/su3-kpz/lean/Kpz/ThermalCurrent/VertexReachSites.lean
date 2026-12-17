import Kpz.ThermalCurrent.VertexReachDecay
import Kpz.Rows.Absorb

/-!
# Fresh sites with a spectator

Apply the same quadratic form to each physical matrix block and sum.
For a fresh site, summing its two indices gives one exact step of the
recursion. The other indices and their correlations are arbitrary.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

open Kpz.Rows.Finite

def lifted (R : Gate α d) (k : ℕ) (M : Joint α d n) :=
  ∑ i, ∑ j, cost R k (blkM M i j)

lemma initial (R : Gate α d) (M : Joint α d n) :
    lifted R 0 M = hn (M - siteHom α _ (ptrA M))^2 := by
  rw [hn_sq_blkM]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [blkM_sub,siteHom_apply,blkM_kron,cost]
  rfl

variable [NeZero d]

omit [NeZero d] in
private lemma split (j : Fin n) (x : Fin d) (F : Cfg d n → Fin d → Cfg d n → Fin d → ℝ) :
    (∑ i, ∑ i', F (Function.update i j x) (i j) (Function.update i' j x) (i' j)) =
      ∑ σ ∈ univ.filter (fun σ : Cfg d n => σ j = x),
      ∑ τ ∈ univ.filter (fun τ : Cfg d n => τ j = x),
        ∑ a, ∑ b, F σ a τ b := by
  rw [sum_cfg_split j x (fun σ a => ∑ i', F σ a (Function.update i' j x) (i' j))]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm (f := fun τ a => ∑ b, F σ a τ b)]
  exact sum_congr rfl fun a _ => sum_cfg_split j x (fun τ b => F σ a τ b)

theorem fresh_step (R : Gate α d) (k : ℕ) {j : Fin n} {M : Joint α d n}
    (hm : (SU α j).Comm M) :
    lifted R k ((R.Rg j)ᴴ * M * R.Rg j) = lifted R (k+1) M := by
  let x : Fin d := ⟨0,NeZero.pos d⟩
  let B := fun i i' : Cfg d n => blkM M i i'
  have he (i i' : Cfg d n) : blkM M i i' = if i j = i' j then
      B (Function.update i j x) (Function.update i' j x) else 0 := by
    ext a b
    simp only [B,blkM,Matrix.of_apply]
    rw [SU_comm_apply hm x]
    split_ifs <;> simp only [Matrix.of_apply,Matrix.zero_apply]
  unfold lifted
  conv_lhs =>
    simp only [blkM_conj_Rg R hm x]
    rw [split j x (fun σ a τ b => cost R k (blkM (vcj R.R (B σ τ)) a b))]
  conv_rhs =>
    simp only [he]
    rw [split j x (fun σ a τ b => cost R (k+1) (if a=b then B σ τ else 0))]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  have ht (a : Fin d) : (∑ b, cost R (k+1) (if a=b then B σ τ else 0)) =
      cost R (k+1) (B σ τ) := by
    rw [sum_eq_single a]
    · simp
    · intro b _ hb; rw [ite_eq_right (Ne.symm hb),cost_zero]
    · simp
  simp only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [cost_succ,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0)]
  rfl

theorem fresh_list (R : Gate α d) (l : List (Fin n)) (hl : l.Nodup) {M : Joint α d n}
    (hm : ∀ j ∈ l, (SU α j).Comm M) :
    hn ((R.Ul l)ᴴ*M*R.Ul l - siteHom α _ (ptrA ((R.Ul l)ᴴ*M*R.Ul l)))^2 =
      lifted R l.length M := by
  induction l generalizing M with
  | nil => simp [Gate.Ul_nil,initial]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let Y := (R.Rg i)ᴴ*M*R.Rg i
    have hf : ∀ j ∈ l, (SU α j).Comm Y := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := R.comm_Rg_of_ne (show j ≠ i by rintro rfl; contradiction)
      exact (SU α j).comm_mul ((SU α j).comm_mul h₂ (hm j (List.mem_cons_of_mem _ hj))) h₁
    have he : (R.Ul (i::l))ᴴ*M*R.Ul (i::l) = (R.Ul l)ᴴ*Y*R.Ul l := by
      simp only [Gate.Ul_cons,conjTranspose_mul,Y,Matrix.mul_assoc]
    rw [he,ih hl hf,List.length_cons]
    exact fresh_step R _ (hm i List.mem_cons_self)

end Reach
end Kpz.ThermalCurrent
