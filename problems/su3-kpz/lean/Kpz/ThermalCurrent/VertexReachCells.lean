import Kpz.ThermalCurrent.VertexReachAbsorption
import Kpz.ThermalCurrent.VertexQuadraticCell

/-!
# Grouping preserves the absorption rate

The Hilbert-Schmidt loss on every fresh list is the sum of the same
quadratic form applied to the physical blocks of the input. It is thus
enough to determine that form on a pure auxiliary input and the full
sweep. Regrouping those sites into cells is a unitary reindexing.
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

open Kpz.Rows.Finite Kpz.Yangian.Cells
variable [NeZero d] [Nonempty α]

omit [Nonempty α] in
lemma full_sweep (R : Gate α d) (n : ℕ) (X : Mat α) :
    hn (registerSweep R X n - siteHom α _ (ptrA (registerSweep R X n)))^2 =
      (Fintype.card (Cfg d n):ℝ) * cost R n X := by
  have h := fresh_list R (lI n) (lI_nodup n)
    (M:=auxHom α _ X) (fun _ _ _ _ => by rw [SU_E]; exact aux_site_comm _ _)
  rw [length_lI] at h
  refine h.trans ?_
  unfold lifted
  simp only [auxHom_apply,blkM_kron,Matrix.one_apply,ite_smul,one_smul,zero_smul]
  have he (i : Cfg d n) :
      (∑ j, cost R n (if i=j then X else 0)) = cost R n X := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj),cost_zero]
    · simp
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

omit [NeZero d] [Nonempty α] in
private lemma extend_trR (Z : Joint α d (m*n)) :
    trR (Cells.extend α (cellMap d m n).toAlgHom Z) = trR Z := by
  have h := extend_contract (cellMap d m n).toAlgHom (fun Y => cellMap_ntr Y) Z 1
  rw [map_one,contract_eq,contract_eq,map_one,map_one,Matrix.one_mul,Matrix.one_mul] at h
  exact h

omit [NeZero d] [Nonempty α] in
private lemma extend_hn (Z : Joint α d (m*n)) :
    hn (Cells.extend α (cellMap d m n).toAlgHom Z)^2 = hn Z^2 := by
  rw [hn_sq,hn_sq,← extend_star _ (fun _ => (conjTranspose_reindex ..).symm),
    ← map_mul,trace_eq_card_mul_trR,trace_eq_card_mul_trR (Zᴴ*Z),
    extend_trR,Fintype.card_congr (pack d m n)]

omit [Nonempty α] in
lemma group_cost (R : Gate α d) (m n : ℕ) (X : Mat α) :
    cost (cellGate R m) n X = cost R (m*n) X := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card (Cfg (d^m) n):ℝ) ≠ 0)
  rw [← full_sweep,← Fintype.card_congr (pack d m n),← full_sweep,
    sweep_cellGate,extend_ptrA,← extend_site,← map_sub,extend_hn]

omit [Nonempty α] in
lemma cost_bound {C c L : ℝ} (h : R.Absorbs C c L) (n : ℕ) (X : Mat α) :
    cost R n X ≤ (C * Real.exp (-(c*n/L)))^2 * hn X^2 := by
  have hb := h n (lI n) (lI_nodup n) (auxHom α _ X)
    (fun _ _ _ _ => by rw [SU_E]; exact aux_site_comm _ _)
  rw [length_lI] at hb
  have he := pow_le_pow_left₀ (hn_nonneg _) hb 2
  rw [mul_pow _ (hn _),hn_sq_auxHom] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos :
    (0:ℝ) < Fintype.card (Cfg d n))
  rw [← full_sweep,mul_left_comm]
  exact he

omit [Nonempty α] in
theorem cell_absorbs {C c L : ℝ} (h : R.Absorbs C c L) (hC : 0 ≤ C) (m : ℕ) :
    (cellGate R m).Absorbs C (c*m) L := by
  intro n l hl M hm
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (hn_nonneg _))
  rw [fresh_list _ _ hl hm,mul_pow _ (hn M),hn_sq_blkM M]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [group_cost]
  simpa only [Nat.cast_mul,mul_assoc] using cost_bound h (m*l.length) (blkM M i j)

end Reach

namespace Quadratic
open Kpz.Yangian.Cells Kpz.ThermalTransport Kpz.Setting
variable [NeZero d] [Nonempty α]

theorem cell_fresh (P : Quadratic V α s h) (m : ℕ) [NeZero m] (hv : 0 < V.cT)
    (u : ℝ) (η : Bond (d^m)) (β : ℝ) : Fresh η β (cellGate (P.gate u) m) := by
  obtain ⟨_,_,hC,hc,ha⟩ := P.absorbs hv u
  exact fresh_of_absorbs η β (Reach.cell_absorbs ha hC.le m)
    (mul_pos hc (Nat.cast_pos.mpr (NeZero.pos m))) zero_lt_one

end Quadratic
end Kpz.ThermalCurrent
