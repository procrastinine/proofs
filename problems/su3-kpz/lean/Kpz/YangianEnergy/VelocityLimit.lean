import Kpz.YangianEnergy.VelocityError
import Kpz.YangianEnergy.VelocityScale

/-!
# A speed bound uniform over the full equilibrium hierarchy

The period is chosen to be a multiple of both cell lengths. The
thermal buffer costs then depend on the equilibrium coefficients but
vanish before the supremum over those coefficients is taken.
-/

noncomputable section
open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate


namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m p l : ℕ} [NeZero d] [NeZero m] [NeZero p] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x c : Flows} {K : ℝ}


theorem velocity_error (hx : width x ≤ m) (hc : width c + 1 ≤ p)
    (hm : p*l = m) (hk : 0 < K) (hK : 4*‖(Q.localTerm (Nat.le_of_succ_le hc)).bond‖ ≤ K) :
    ∃ R D : BufferRate, ∀ {r n L : ℕ} [NeZero L], 1 ≤ r → r ≤ n → 32*n = L →
      ∀ t : ℝ, 0 ≤ t → speedFor K*t ≤ ((l*n:ℕ):ℝ) →
      ‖gibbs (Q.flow (m*L) x) 1
        (segmentSpin (V.act v) 0 (2*(m*(8*n))) * segmentSpin (V.act v) (2*(m*(8*n))) (m*L))‖ ≤
        R.bound r L + (8*(m:ℝ)*‖V.act v‖)^2 * r^2 ∧
      |Velocity.test (Q.flow (m*L) x) (Q.flow (m*L) c) (segmentSpin (V.act v) 0 (2*(m*(8*n))))
        (Q.read v (.current c) (((3*(m*(8*n)):ℕ):Fin (m*L))-1)) t| ≤ D.bound r L := by
  have hl : 0 < l := Nat.pos_of_mul_pos_left (hm.symm ▸ NeZero.pos m)
  have hp : Probe.width (.current c) ≤ m := hc.trans (hm ▸ Nat.le_mul_of_pos_right p hl)
  obtain ⟨U⟩ := UniformRing.exists_uniform (d^m) (norm_nonneg (Q.localTerm hx).bond)
  obtain ⟨B,hb,hB⟩ := Q.read_norm v (.current c) hp
  have hu := U.pos
  have hρ := U.rate
  let R : BufferRate := ⟨12*U.C*(‖V.act v‖*m)^2, U.ρ, 2, by positivity, U.rate, U.decay⟩
  let D : BufferRate := ⟨(4*U.C+2)*‖V.act v‖*m*B, max U.ρ (3/4:ℝ), 3, by positivity,
    lt_max_of_lt_left U.rate, max_lt U.decay (by norm_num)⟩
  refine ⟨R,D,?_⟩
  intro r n L _ hr hn he t ht hv
  constructor
  · refine (Q.velocity_variance v hx U (n:=8*n) (L:=L)
      (by omega) hr (by omega)).trans_eq ?_
    simp only [R,BufferRate.bound,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have h := Q.velocity_distant v hx U (Nat.le_of_succ_le hc) hm he hr hn hk hK ht hv
  refine h.trans ((mul_le_mul_of_nonneg_left (hB (n:=L) (by omega) _) (by positivity)).trans_eq ?_)
  simp only [D,BufferRate.bound,Nat.cast_mul]
  ring

lemma velocity_at (hc : width c + 1 ≤ p) (hx : width x ≤ m) (hm : p*l = m)
    (hk : 0 < K) (hK : 4*‖(Q.localTerm (Nat.le_of_succ_le hc)).bond‖ ≤ K) :
    |Q.drift v c x| ≤ 8*p*speedFor K * Q.susceptibility v x := by
  have hpos := NeZero.pos p
  let b := 8*(p:ℝ)*speedFor K
  have hb : 0 < b := by have := speedFor_pos hk; unfold b; positivity
  have hl : 0 < l := Nat.pos_of_mul_pos_left (hm.symm ▸ NeZero.pos m)
  have hp : Probe.width (.current c) ≤ m := hc.trans (hm ▸ Nat.le_mul_of_pos_right p hl)
  have hs : Probe.width .spin ≤ m := show 1 ≤ m from NeZero.pos m
  obtain ⟨R,D,he⟩ := Q.velocity_error v hx hc hm hk hK
  have hseq : Tendsto (fun r : ℕ => 32*r^3) atTop atTop :=
    tendsto_atTop_mono (fun r => (Nat.le_self_pow (by decide : 3 ≠ 0) r).trans
      (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 32))) tendsto_id
  refine Velocity.limit (v:=b) (C:=(8*(m:ℝ)*‖V.act v‖)^2) R D
    ((Q.response_limit v hp hx).comp hseq) ((Q.response_limit v hs hx).comp hseq) ?_
  intro r hr
  let n := r^3
  let L := 32*n
  let N' := m*(8*n)
  have hrn : r ≤ n := Nat.le_self_pow (by decide : 3 ≠ 0) r
  have hL : 4 ≤ L := by unfold L; omega
  let _ : NeZero L := ⟨by omega⟩
  have hN : n ≤ N' := (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 8)).trans
    (Nat.le_mul_of_pos_left _ (NeZero.pos m))
  have h₀ : 0 < (N':ℝ) := by exact_mod_cast hr.trans (hrn.trans hN)
  have h₁ : 4*N' = m*L := by unfold N' L; ring
  have h₂ := Nat.le_mul_of_pos_right m (NeZero.pos L)
  obtain ⟨t,ht,htest⟩ := Q.velocity_cut v (c:=c) (hp.trans h₂) (hx.trans h₂) h₁
    (div_pos h₀ hb)
  have hv : speedFor K * t ≤ ((l*n:ℕ):ℝ) := by
    refine (mul_le_mul_of_nonneg_left ht.2.le (speedFor_pos hk).le).trans_eq ?_
    unfold N' b
    rw [← hm]
    push_cast
    have := speedFor_pos hk
    field_simp
  obtain ⟨hvar,hgain⟩ := he (L:=L) hr hrn rfl t ht.1.le hv
  have h₃ := htest.trans (add_le_add_right (mul_le_mul_of_nonneg_left hgain
    (by norm_num : (0:ℝ) ≤ 8)) _)
  exact Velocity.scale (r:=r) (N:=N') (L:=((m*L:ℕ):ℝ)) (by exact_mod_cast hr)
    (by exact_mod_cast hN) (by exact_mod_cast h₁.symm) hb (R.nonneg _ _) (sq_nonneg _)
    h₃ hvar

end Kpz.Yangian.RationalSquare
