import Kpz.YangianEnergy.Crossing

/-!
# Uniform comparison of a full open cut with a ring window

At an open cut the two spin sums reach all the way to the ends.
Removing their outer parts costs an exponentially small error by
clustering. This leaves the same interior window that defines the
first spin moment on a ring.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Periodic.UniformRing

open Kpz.Setting

variable {d n k : ℕ} [NeZero d] {K : ℝ} {h : Two d}
    (U : UniformRing d K) (hh : hᴴ = h) (hk : ‖h‖ ≤ K) (q : One d)

include hk

lemma open_window {o : ℕ} (hl : 3*k+2 ≤ o) (hr : o+k*8+(3*k+1) ≤ n) :
    ‖gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) 1
        (crossing q o (o+k*4) (o+k*8)) -
      bulkValue (openBond hh) 1 (crossing (L:=k*8+1) q 0 (k*4) (k*8))‖ ≤
        U.C * U.ρ^k * (‖q‖*(k*8+1:ℕ))^2 := by
  have ht := WindowError.chain U.B (U.static hh hk) hl hr (crossing q 0 (k*4) (k*8))
  rw [pad_crossing q (by omega) (by omega) (by omega)] at ht
  have := U.pos
  have := U.rate
  have := U.B.qpos
  exact ht.trans (mul_le_mul (mul_le_mul U.change
    (pow_le_pow_left₀ (by positivity) U.lower _) (by positivity) U.pos.le) (crossing_norm ..)
    (norm_nonneg _) (by positivity))

lemma open_extend {a b j : ℕ}
    (h₀ : ∀ x y, gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) 1
      (segmentSpin q x y) = 0)
    (h₁ : a + 2*k+1 ≤ j) (h₂ : j + 2*k+1 ≤ b) (h₃ : b ≤ n+1) :
    ‖gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) 1 (crossing q 0 j (n+1)) -
      gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) 1 (crossing q a j b)‖ ≤
      2*U.C * U.ρ^k * (‖q‖*(n+1:ℕ))^2 := by
  have := U.pos
  have := U.rate
  have := U.B.qpos
  have := U.B.coeff_pos
  have hm : correctionBound (openBond hh) (1/2) ≤ U.M :=
    (correctionBound_mono _ (by norm_num : |(1:ℝ)/2| ≤ |1|)).trans (U.static hh hk)
  have ht {u w z r : ℕ} (hw : w + 2*k+1 ≤ z) (hz : z ≤ n+1) :
      ‖gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) 1
        (segmentSpin q u w * segmentSpin q z r)‖ ≤ U.C * U.ρ^k * (‖q‖*(n+1:ℕ))^2 := by
    have he := finite_decay (openBond hh) univ U.B hm (segmentSpin_before q u w)
      (segmentSpin_after q z r) hz (Or.inr hw)
    rw [connected,h₀,zero_mul,sub_zero] at he
    have he' := (le_div_iff₀ (pow_pos U.B.qpos k)).mpr he
    rw [div_eq_mul_inv,← inv_pow,mul_right_comm,mul_right_comm U.B.coeff] at he'
    rw [sq,← mul_assoc]
    exact he'.trans (mul_le_mul (mul_le_mul (mul_le_mul U.coeff
      (pow_le_pow_left₀ (by positivity) U.lower _) (by positivity) U.pos.le)
      (segmentSpin_norm ..) (norm_nonneg _) (by positivity))
      (segmentSpin_norm ..) (norm_nonneg _) (by positivity))
  rw [crossing_split q (Nat.zero_le a) (by omega : a ≤ j) (by omega : j ≤ b) h₃,
    gibbs_add,gibbs_add,add_assoc,add_sub_cancel_left]
  refine (norm_add_le ..).trans ((add_le_add
    (ht h₁ (by omega)) (ht h₂ h₃)).trans_eq ?_)
  ring

theorem open_compare [NeZero k] (hL : 4 ≤ k*32)
    (hn : 16*k ≤ n+1) (hn' : n+1 < 16*(k+1))
    (h₀ : ∀ x y, gibbs (bondEnergy (openBond hh) (univ : Finset (Fin (edges n)))) 1
      (segmentSpin q x y) = 0) :
    ‖gibbs (bondEnergy (openBond hh) (univ : Finset (Fin (edges n)))) 1
        (crossing q 0 (n+2) (edges n+1)) -
      gibbs (hamiltonian hL h) 1 (crossing q (k*12) (k*16) (k*20))‖ ≤
        (5*U.C * (‖q‖*64)^2) * ((k:ℝ)^2 * U.ρ^k) := by
  let o := n+2-k*4
  have hp := NeZero.pos k
  have he : edges n = 2*(n+1) := rfl
  have hj : o+k*4 = n+2 := by unfold o; omega
  have ht := U.open_extend hh hk q (k:=k) (a:=o) (j:=n+2) (b:=o+k*8)
    h₀ (by omega) (by omega) (by omega)
  have ha := U.open_window hh hk q (n:=edges n) (o:=o) (k:=k) (by omega) (by omega)
  rw [hj] at ha
  have hb := U.crossing_window hh hk q hL (o:=k*12) (n:=k) (by omega) (by omega)
  rw [show k*12+k*4 = k*16 by omega,show k*12+k*8 = k*20 by omega,norm_sub_rev] at hb
  have hc := U.pos
  have hr := U.rate
  have hu : ((edges n+1:ℕ):ℝ) ≤ 64*(k:ℝ) := by exact_mod_cast (by omega : edges n+1 ≤ 64*k)
  have hv : ((k*8+1:ℕ):ℝ) ≤ 64*(k:ℝ) := by exact_mod_cast (by omega : k*8+1 ≤ 64*k)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha hb)) |>.trans ?_)
  calc
    _ ≤ 2*U.C*U.ρ^k * (‖q‖*(64*k))^2 +
        (U.C*U.ρ^k * (‖q‖*(64*k))^2 + 2*U.C*U.ρ^k * (‖q‖*(64*k))^2) := by gcongr
    _ = _ := by ring

end Kpz.Yangian.Periodic.UniformRing
