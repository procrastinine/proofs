module

public import Kpz.Profile.WaveSquareAffine

/-!
# The two-sided change of origin preserves the trace

The two outgoing factors acquire constant unitary multipliers fixed
by the balance equation at the new origin. In the relative loop they
leave only a common left factor, which cancels in the observable.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {A : Table n} {q : ℝ}

namespace Factorization

lemma special_rebased (h : A.Factorization) (q : ℝ) (e o : Bool) :
    Special ((Table.rebase q A).read e o) := by
  have hp := h.special false false
  have hq := h.special true false
  have hr := h.special true true
  have hs := h.special false true
  have a := affine_diff q false
  have b := affine_diff q true
  cases e <;> cases o
  · exact (hp.star (base q false)).mul (hp.compose a (affine_conj _ _))
  · exact (((hq.const (base q true)).mul (hs.star (base q false))).mul
      (hs.compose a (affine_conj _ _))).mul (hq.star (base q true))
  · exact (hq.compose b (affine_conj _ _)).mul (hq.star (base q true))
  exact (((hp.star (base q false)).mul (hr.compose b (affine_conj _ _))).mul
    (hr.star (base q true))).mul (hp.const (base q false))

lemma rebased_zero (h : A.Factorization) (q : ℝ) (e o : Bool) :
    (Table.rebase q A).read e o 0 = 1 := by
  have hu (e o) := (h.special e o).unit (base q e)
  cases e <;> cases o <;>
    simp only [rebase_read,rebased,Bool.false_eq_true,ite_false,ite_true,shifted,
      adjust,edge_value,affine_zero,P,Q,R,S]
  · exact hu _ _
  · rw [Matrix.mul_assoc _ _ (A.read false true _),hu,Matrix.mul_one,
      mul_eq_one_comm.mp (hu _ _)]
  · exact mul_eq_one_comm.mp (hu _ _)
  rw [Matrix.mul_assoc _ (A.read true true _),mul_eq_one_comm.mp (hu _ _),Matrix.mul_one,hu]

lemma changed_balance (h : A.Factorization) (hq : 0 < q) {w : ℂ} (hw : w ≠ -1) :
    A.P (affine q false w) * A.Q (affine q true (localize 1 w)) =
      A.R (affine q true (localize 1 w)) * A.S (affine q false w) := by
  obtain ⟨hn,he⟩ := affine_cross hq hw
  rw [← he]
  exact h.balance _ hn

private lemma reassemble (P Q R S U V D E : MatrixAt n)
    (hb : P * Q = R * S) (ho : U * V = D * E)
    (hd : Dᴴ * D = 1) (he : E * Eᴴ = 1) :
    (Uᴴ * P) * (Q * Vᴴ) =
      (Uᴴ * R * Dᴴ * U) * (V * Eᴴ * S * Vᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U V,ho,Matrix.mul_assoc D E,← Matrix.mul_assoc E Eᴴ,he,
    Matrix.one_mul,← Matrix.mul_assoc Dᴴ D,hd,Matrix.one_mul,
    ← Matrix.mul_assoc P Q,hb,Matrix.mul_assoc]

theorem rebase (h : A.Factorization) (hq : 0 < q) :
    (Table.rebase q A).Factorization := by
  refine assemble (h.special_rebased q) (h.rebased_zero q) ?_
  intro w hw
  have ho := h.changed_balance hq (w := 0) (by simp)
  simp only [localize,zero_div,affine_zero] at ho
  have hx := reassemble _ _ _ _ _ _ _ _ (h.changed_balance hq hw) ho
    ((h.special true true).unit (base q true))
    (mul_eq_one_comm.mp ((h.special false true).unit (base q false)))
  unfold Balanced
  simp only [P,Q,R,S,rebase_read,rebased,Bool.false_eq_true,ite_false,ite_true,shifted,adjust,
    edge_value] at hx ⊢
  exact hx

lemma rebase_loop (h : A.Factorization) (q : ℝ) (a : ℂ) :
    loop 1 a (Table.rebase q A) =
      ((A.P (base q false))ᴴ * A.R (base q true)) * loop q a A := by
  unfold loop Table.ratio R P
  simp only [rebase_read,rebased,Bool.false_eq_true,ite_false,ite_true,shifted,adjust,
    edge_value,affine_conj,affine_near,affine_far,R,P,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A.read false false (base q false))
    (A.read false false (base q false))ᴴ,mul_eq_one_comm.mp ((h.special false false).unit _),
    Matrix.one_mul]

theorem rebase_pair (h : A.Factorization) (q : ℝ) (a b : ℂ) :
    (loop 1 a (Table.rebase q A))⁻¹ * loop 1 b (Table.rebase q A) =
      (loop q a A)⁻¹ * loop q b A := by
  let D := (A.P (base q false))ᴴ * A.R (base q true)
  have hd : Dᴴ * D = 1 := by
    unfold D P R
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc
      (A.read false false _),mul_eq_one_comm.mp ((h.special false false).unit _),
      Matrix.one_mul,(h.special true true).unit]
  rw [h.rebase_loop,h.rebase_loop]
  change (D * _)⁻¹ * (D * _) = _
  have hi : ((loop q a A)⁻¹ * Dᴴ) * (D * loop q a A) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D,hd,Matrix.one_mul,h.unit]
  rw [Matrix.inv_eq_left_inv hi,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D,hd,Matrix.one_mul]

end Factorization

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
