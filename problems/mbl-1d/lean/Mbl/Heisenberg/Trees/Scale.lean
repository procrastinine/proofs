module

public import Mbl.Heisenberg.Trees.Size

/-!
# The total cost of scale choices

At a commutator of scale r, both children have length at least r. The
weight bound on interval length then lets one pay for the binary digits
of r by subtracting twice the binary logarithm of the weight from the
budget of each subtree. The same subtraction pays for the scale of the
paired inverse.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

variable {b : Grid} {T : Tree b}

lemma log_product (a d : ℕ) :
    Nat.log 2 (a*d) ≤ Nat.log 2 a + Nat.log 2 d + 1 := by
  have ht := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d)
  rw [← pow_add] at ht
  have := Nat.log_lt_of_lt_pow' (by omega) ht
  omega

lemma log_scaled {m r : ℕ} (hm : m ≤ 128 * (r+1)) :
    Nat.log 2 m ≤ Nat.log 2 (r+1) + 8 := by
  have h := (Nat.log_mono_right (b := 2) hm).trans (log_product _ _)
  rw [show Nat.log 2 128 = 7 from by decide] at h
  omega

lemma log_pair (a d : ℕ) :
    Nat.log 2 (a+d+1) ≤ Nat.log 2 (a+1) + Nat.log 2 (d+1) + 1 :=
  (Nat.log_mono_right (show a+d+1 ≤ (a+1)*(d+1) by nlinarith)).trans (log_product _ _)

lemma log_join {r a d : ℕ} (ha : r ≤ (6*R+1)*a) (hd : r ≤ (6*R+1)*d) :
    Nat.log 2 (r+1) + Nat.log 2 (a+d+1) ≤ Nat.log 2 (a+1) + Nat.log 2 (d+1) + 10 := by
  unfold R at ha hd
  have h : (r+1)*(a+d+1) ≤ 256*((a+1)*(d+1)) := by
    nlinarith [Nat.mul_le_mul_right (d+1) ha, Nat.mul_le_mul_right (a+1) hd]
  have hl : Nat.log 2 (r+1) + Nat.log 2 (a+d+1) ≤ Nat.log 2 ((r+1)*(a+d+1)) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (Nat.pow_log_le_self _ (by omega))
  have hu := (Nat.log_mono_right (b := 2) h).trans (log_product _ _)
  rw [show Nat.log 2 256 = 8 from by decide] at hu
  have := log_product (a+1) (d+1)
  omega

def scales : Tree b → ℕ
  | leaf .. | stop .. => 0
  | comm X Y _ => X.scales + Y.scales + Nat.log 2 (X.principal.len+1)
  | inv0 X .. => X.scales + Nat.log 2 (X.span.len+1)
  | inv1 X Y .. => X.scales + Y.scales + Nat.log 2 (X.span.len+1)
  | inv2 X Y Z .. => X.scales + Y.scales + Z.scales + Nat.log 2 (X.span.len+1)

lemma Coded.scales_aux (h : T.Coded) :
    T.scales + 2*Nat.log 2 (T.weight+1) + 20 ≤ 22*T.weight +
      (if T.isInv then Nat.log 2 (T.principal.len+1) else 0) := by
  induction h with
  | leaf =>
    simp only [scales,weight,isInv,Bool.false_eq_true,↓reduceIte]
    decide
  | @stop J P δ m hj =>
    have := hj.len_pos
    have := Nat.log_lt_self 2 (show J.len + 1 ≠ 0 by omega)
    cases m <;> simp [scales,weight,isInv] <;> omega
  | comm hx hy hi hr _ hl _ ihx ihy =>
    have hc := log_join (hx.principal.length.trans hx.width) (hl.trans hy.width)
    simp [hi,hr] at ihx ihy
    simp [scales,weight,isInv]
    omega
  | inv0 _ hm _ ihx =>
    simp [hm.regular] at ihx
    simp [scales,weight,isInv,Tree.principal]
    omega
  | @inv1 X Y _ _ _ _ _ hm _ ha _ ihx ihy =>
    have hc := log_pair X.weight Y.weight
    simp [hm.regular,ha.regular] at ihx ihy
    simp [scales,weight,isInv,Tree.principal]
    omega
  | @inv2 X Y Z _ _ _ _ _ _ hm _ ha _ ha' _ ihx ihy ihz =>
    have hc := log_pair X.weight Y.weight
    have hc' := log_pair (X.weight+Y.weight) Z.weight
    simp [hm.regular,ha.regular,ha'.regular] at ihx ihy ihz
    simp [scales,weight,isInv,Tree.principal]
    omega

theorem Coded.scales_bound (h : T.Coded) : T.scales ≤ 143*T.weight := by
  have ha := h.scales_aux
  have hb := h.principal.length.trans h.width
  have hc := Nat.log_lt_self 2 (show T.principal.len + 1 ≠ 0 by omega)
  unfold R at hb
  split at ha <;> omega

end Mbl.Heisenberg.Rotation.Tree
