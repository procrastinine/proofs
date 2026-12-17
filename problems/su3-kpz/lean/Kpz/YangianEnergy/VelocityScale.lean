import Kpz.YangianEnergy.WardRate

/-!
# Scaling a finite velocity test

A buffer of size r and a volume proportional to its cube make
both the strip variance per unit length and the Lieb–Robinson
error tend to zero.
-/

noncomputable section
open Filter
open scoped Topology

namespace Kpz.Yangian.Periodic

theorem BufferRate.cubic (R : BufferRate) :
    Tendsto (fun r : ℕ => R.bound r (32*r^3)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (3*R.k) R.pos.le R.decay).const_mul
    (R.C * (32:ℝ)^R.k)
  rw [mul_zero] at h
  convert h using 1
  funext r
  simp only [bound,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,pow_mul]
  ring

namespace Velocity

lemma scale {a u χ v E C D N L r : ℝ} (hr : 1 ≤ r) (hN : r^3 ≤ N)
    (hL : L = 4*N) (hv : 0 < v) (he : 0 ≤ E) (hc : 0 ≤ C)
    (h : 4 * |u| ≤ (L * χ + 4*a) / (N/v) + 8*D)
    (ha : a ≤ E + C*r^2) : |u| ≤ v*χ + v*(E + C/r) + 2*D := by
  have hr' : 0 < r := by linarith
  have hN₁ : 1 ≤ N := (one_le_pow₀ hr).trans hN
  have hN' : 0 < N := by linarith
  have hs : a/N ≤ E + C/r := by
    rw [div_le_iff₀ hN',add_mul]
    refine ha.trans (add_le_add (le_mul_of_one_le_right he hN₁) ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hN (div_nonneg hc hr'.le))
    field_simp
  rw [hL,show (4*N*χ + 4*a)/(N/v) = 4*(v*χ + v*(a/N)) by field_simp] at h
  linarith [mul_le_mul_of_nonneg_left hs hv.le]

theorem limit {v C u χ : ℝ} {g f : ℕ → ℝ} (R D : BufferRate)
    (hg : Tendsto g atTop (𝓝 u)) (hf : Tendsto f atTop (𝓝 χ))
    (h : ∀ r : ℕ, 1 ≤ r → |g r| ≤ v*f r +
      v*(R.bound r (32*r^3)+ C/r) + 2*D.bound r (32*r^3)) :
    |u| ≤ v*χ := by
  have hz : Tendsto (fun r : ℕ => C/(r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((hf.const_mul v).add ((R.cubic.add hz).const_mul v)).add
    (D.cubic.const_mul 2)
  simp only [add_zero,mul_zero] at he
  exact le_of_tendsto_of_tendsto hg.abs he ((eventually_ge_atTop 1).mono h)

end Velocity
end Kpz.Yangian.Periodic
