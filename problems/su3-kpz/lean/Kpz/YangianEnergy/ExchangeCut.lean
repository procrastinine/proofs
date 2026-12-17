import Kpz.YangianEnergy.ExchangeInterval

/-!
# The Ward identity with a partial energy insertion

Taking the difference of two cuts leaves a product of a partial spin
and the spins on its two sides. The exchange commutator contributes
one spin at each of the endpoints of the energy interval.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Fin.NatCast

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable {a b e f u w r s : ℕ}

namespace Periodic

variable {H W : ChainOp d L}

omit [NeZero d] [NeZero L] in
lemma segment_left (q : One d) (k : Fin L) : segmentSpin q 0 k.val = left k q := by
  unfold segmentSpin left
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

omit [NeZero d] [NeZero L] in
lemma segment_right (q : One d) (k : Fin L) : segmentSpin q k.val L = right k q := by
  unfold segmentSpin right
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

omit [NeZero L] in
theorem crossing_mean (hh : ∀ v, Commute H (charge (V.act v)))
    (hw : ∀ v, Commute W (charge (V.act v))) (v : Fin N → ℝ) (he : e < L) :
    gibbs H 1 (W * spinDeriv (segmentSpin (V.act v) 0 e) (ordered V (V.act v) L)) =
      -(G.Cadj:ℂ) * gibbs H 1 (W * crossing (V.act v) 0 e L) := by
  have hr (v : Fin N → ℝ) := insertedMean_rotation (V.act v) H W 1 (hh v) (hw v)
  have ht (a : Fin N) : rotationZero (insertedMean H W 1) (V.T a) := by
    rw [← V.act_single]
    exact hr _
  let k : Fin L := ⟨e,he⟩
  rw [crossing,segment_left _ k,segment_right _ k]
  exact crossing_functional _ k v ht (hr v)

omit [NeZero L] in
theorem segment_ordered (hh : ∀ v, Commute H (charge (V.act v)))
    (hw : ∀ v, Commute W (charge (V.act v))) (v : Fin N → ℝ) (he : e ≤ f) (hf : f < L) :
    gibbs H 1 (W * spinDeriv (segmentSpin (V.act v) e f) (ordered V (V.act v) L)) =
      -(G.Cadj:ℂ) * gibbs H 1 (W * (crossing (V.act v) e f L - crossing (V.act v) 0 e f)) := by
  let q := V.act v
  have ho : segmentSpin (L := L) q e f = segmentSpin q 0 f - segmentSpin q 0 e :=
    eq_sub_of_add_eq' (segmentSpin_split q (Nat.zero_le _) he).symm
  have hs : crossing (L := L) q e f L - crossing q 0 e f = crossing q 0 f L - crossing q 0 e L := by
    rw [crossing,crossing,crossing,crossing,
      segmentSpin_split q (Nat.zero_le e) he,segmentSpin_split q he hf.le,add_mul,mul_add]
    abel
  have hd (A B Y : ChainOp d L) : spinDeriv (A-B) Y = spinDeriv A Y - spinDeriv B Y := by
    rw [spinDeriv_swap,spinDeriv,← ad_apply,map_sub,smul_sub,neg_sub,
      spinDeriv_swap A,spinDeriv_swap B,neg_sub_neg]
    rfl
  rw [ho,hs,hd,Matrix.mul_sub,Matrix.mul_sub,gibbs_sub,gibbs_sub,
    crossing_mean hh hw v hf,crossing_mean hh hw v (he.trans_lt hf),mul_sub]

theorem exchange_cut (hL : 4 ≤ L) (hh : hᴴ = h) (hi : Invariant V h)
    (ht : Test V h σ (V.act v)) (hH : ∀ y, Commute H (charge (V.act y)))
    (ha : a ≤ b) (hb : b < L) (he : e ≤ f) (hf : f < L) :
    let W := centeredExchange hL h H a b
    let S := segmentSpin (L := L) (V.act v) e f
    gibbs H 1 (spinDeriv (W * S) (ordered V (V.act v) L)) =
      (σ:ℂ) * (gibbs H 1 (loc (a:Fin L) (V.act v) * S) -
        gibbs H 1 (loc (b:Fin L) (V.act v) * S)) -
      (G.Cadj:ℂ) * gibbs H 1 (W * (crossing (V.act v) e f L - crossing (V.act v) 0 e f)) := by
  intro W S
  have hW (y : Fin N → ℝ) : Commute W (charge (V.act y)) :=
    centeredExchange_spin hL h H (hi.act y) _ _
  have hp (A B Y : ChainOp d L) :
      spinDeriv (A*B) Y = spinDeriv A Y * B + A * spinDeriv B Y := by
    rw [spinDeriv_swap,spinDeriv_mul,spinDeriv_swap A,spinDeriv_swap B,neg_mul,mul_neg,neg_add]
  rw [hp,gibbs_add,segment_ordered hH hW v he hf,centeredExchange_deriv hL h H hh hi ht ha hb,
    Matrix.smul_mul,Matrix.sub_mul,gibbs_smul,gibbs_sub,neg_mul,← sub_eq_add_neg]

end Periodic
end Kpz.Yangian
