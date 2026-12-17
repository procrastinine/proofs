import Kpz.YangianEnergy.CellDecay

/-!
# The vanishing boost error on periodic chains

With four times k cells we choose a test at the midpoint, leaving
at least k cells between the support and either end. A spin field
of size equal to the square root of the exponential decay factor
balances the two errors in the response recurrence.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Cells
open scoped Matrix.Norms.L2Operator

namespace RationalSquare

private lemma divided_error {n t δ Y A W P y a w b x : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (hy' : Y ≤ n*y) (ha' : A ≤ a*n^2) (hw' : W ≤ n*w) (hb' : P ≤ b*n^2)
    (he : t * |x| ≤ 2 * (δ * n^5 * t^2) + Y^2 * (16 * W * A + 6 * P) * t^2) :
    |x| ≤ (2*δ + y^2 * (16*w*a + 6*b)) * n^5 * t := by
  have hn' := zero_le_one.trans hn
  have hp : P ≤ b*n^3 :=
    hb'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by norm_num)) hb)
  have hu : 16 * W * A + 6 * P ≤ 16 * (n*w) * (a*n^2) + 6 * (b*n^3) := by gcongr
  apply le_of_mul_le_mul_left _ ht
  refine he.trans ?_
  calc
    _ ≤ 2 * (δ * n^5 * t^2) + (n*y)^2 * (16 * (n*w) * (a*n^2) + 6 * (b*n^3)) * t^2 := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY hy' _) (by positivity))
    _ = _ := by ring

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {p : Probe} {x : Flows}

private lemma centre (m k : ℕ) [NeZero m] [NeZero k] (hk : 8 ≤ k) :
    ∃ j : Fin (m*(4*k)), m*(k+1) ≤ j.val ∧ j.val + m*(k+1) ≤ m*(4*k) ∧
      Apart (4*m+8) j 0 := by
  have hm := NeZero.pos m
  have h₁ := Nat.mul_le_mul_left m (show k+1 ≤ 2*k by omega)
  have h₂ := Nat.mul_le_mul_left m (show 16 ≤ 2*k by omega)
  have h₃ : m*(4*k) = m*(2*k) + m*(2*k) := by ring
  let j : Fin (m*(4*k)) := ⟨m*(2*k),by omega⟩
  have hj : j.val = m*(2*k) := rfl
  exact ⟨j, by omega, by omega, Apart.of_interval (by omega) (by omega)⟩

theorem boost_estimate (hx : 2 * width x < m) (hp : p.width < m)
    (hp' : (Probe.current p.successor).width ≤ m) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, 8 ≤ k →
      |deriv (Q.responseCurve v m p x (shift x) (4*k)) 0 +
        Q.ringResponse v (.current p.successor) x (m*(4*k))| ≤ C * (k:ℝ)^5 * ρ^k := by
  have hx' : width x + 1 ≤ m := by omega
  have hW := (width_shift x).trans hx'
  have hY : Probe.spin.width ≤ m := NeZero.pos m
  let Y := (Q.probeTerm v .spin hY).bond
  let W := (Q.localTerm hW).bond
  obtain ⟨C,ρ,hc,hρ,hρ',he⟩ := Q.cell_decay v hx
  obtain ⟨a,ha,hA⟩ := Q.read_norm v p hp.le
  obtain ⟨b,hb,hB⟩ := Q.read_norm v (.current p.successor) hp'
  obtain ⟨z,hz,hZ⟩ := Q.flux_norm hx'
  let σ := Real.sqrt ρ
  have hs : 0 < σ := Real.sqrt_pos.mpr hρ
  have hs' : σ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hρ')
  let δ := C*z*a
  have hδ : 0 ≤ δ := by unfold δ; positivity
  refine ⟨(2*δ + ‖Y‖^2 * (16*‖W‖*a + 6*b)) * 4^5,σ,by positivity,hs,hs',?_⟩
  intro k hk
  let _ : NeZero k := ⟨by omega⟩
  let n := 4*k
  let L := m*n
  have hn : 4 ≤ n := by unfold n; omega
  have hm := Nat.le_mul_of_pos_right m (NeZero.pos n)
  have hl : 4 ≤ L := hn.trans (Nat.le_mul_of_pos_left n (NeZero.pos m))
  obtain ⟨j,hj,hj',hj₀⟩ := centre m k hk
  obtain ⟨i,hi⟩ := Q.saw_read v p hl hp.le (by
      by_contra! h
      exact hj₀ (Nat.zero_le _) ((Nat.le_of_lt j.isLt).trans h)
        (by simp)) j hj₀
  have hA' := hA hn j
  have hB' := hB hn i
  have hZ' := hZ hn
  have ht : 0 < σ^k := pow_pos hs k
  have hbnd (b : ℝ) (u : 0 ≤ b) (u' : b ≤ 1) :
      (L:ℝ) * ‖canonical (tilt (Q.flow L x) 1 (charge (V.act v)) b)
        (Q.read v p j) (Q.seamFlux x)‖ ≤ δ * (n:ℝ)^5 * (σ^k)^2 := by
    have hd := he hn hp (by omega : 1 ≤ k) (by unfold n; omega) hj hj'
      (Q.read_around v p j) b u u'
    have hsq : (σ^k)^2 = ρ^k := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ.le]
    rw [hsq]
    refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg L)).trans ?_
    calc
      _ = C * ρ^k * ((L:ℝ) * ‖Q.seamFlux (L := L) x‖) * ‖Q.read v p j‖ := by ring
      _ ≤ C * ρ^k * (z * (n:ℝ)^3) * (a * (n:ℝ)^2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hZ' (by positivity)) hA' (norm_nonneg _)
          (by positivity)
      _ = _ := by unfold δ; ring
  have hr := Q.saw_response v hl (hx'.trans hm) (hp.le.trans hm) (hp'.trans hm) i j hi hbnd
    ht (pow_le_one₀ hs.le hs'.le)
  have hY' : ‖charge (L := L) (V.act v)‖ ≤ n * ‖Y‖ := Q.extensive_norm v .spin hY hn
  have hW' : ‖Q.flow L (shift x)‖ ≤ n * ‖W‖ := Q.flow_norm hW hn
  refine (divided_error (by exact_mod_cast NeZero.pos n : 1 ≤ (n:ℝ)) ht
    ha (norm_nonneg _) hb (norm_nonneg _) (norm_nonneg _) hY' hA' hW' hB' hr).trans_eq ?_
  unfold n
  push_cast
  ring

end RationalSquare
end Kpz.Yangian
