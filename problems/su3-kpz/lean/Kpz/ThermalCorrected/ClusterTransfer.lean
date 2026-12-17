import Kpz.ThermalCorrected.ClusterError

/-!
# The scalar transfer after summing over unmarked blocks

The probability law and variance are supported on single cells. The
true transfer has a term for every connected list, and the error in
the sum of absolute values is cubic in the rapidity parameter up to
the third inverse power of the auxiliary spin.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

namespace Cluster

variable {L : Law}

variable (R : Rates L m) {B C D a s : ℝ}



def transfer (L : Law) (f : Cluster m → ℂ) (w : Cluster m) := (mass L w:ℂ) * f w

def prototype (a s : ℝ) (v : Cell m → ℝ) (w : Cluster m) : ℂ :=
  if links w = 0 then ((1-a^2/s^2*v w.1:ℝ):ℂ) else 0

def transferCost (C : ℝ) := bound R 0 * ((2/R.q)^2*C)

def transferTail (B : ℝ) := bound R 0 * (B/R.q)^3

variable {f : Cluster m → ℂ} {v : Cell m → ℝ}

lemma transfer_error (L : Law) (a s : ℝ) (v : Cell m → ℝ) (f : Cluster m → ℂ)
    (w : Cluster m) :
    ‖transfer L f w - ((base L w * (1-a^2/s^2*v w.1):ℝ):ℂ)‖ =
      mass L w * ‖f w - prototype a s v w‖ := by
  rw [← Complex.norm_of_nonneg (nonnegative L w),← norm_mul,mul_sub,transfer]
  congr 2
  unfold prototype base
  split <;> simp
  ring

theorem transfer_sum (hC : 0 ≤ C) (ha : 0 ≤ a) (hB : 0 ≤ B) (hs : 0 < s)
    (hb : B/R.q ≤ s)
    (hf : ∀ w, links w ≤ 2 → ‖f w - prototype a s v w‖ ≤
      2^links w * (Real.exp (R.c*size w) * (size w:ℝ)^2) * (C*a^3/s^2))
    (hg : ∀ w, ‖f w‖ ≤ (B/s)^links w) :
    let E := fun w => ‖transfer L f w - ((base L w * (1-a^2/s^2*v w.1):ℝ):ℂ)‖
    Summable E ∧ (∑' w, E w) ≤ (transferCost R C*a^3 + transferTail R B/s)/s^2 := by
  dsimp only
  have hx (w) (hw : 3 ≤ links w) : ‖f w - prototype a s v w‖ ≤ (B/s)^links w*1 := by
    simpa [prototype,show links w ≠ 0 by omega] using hg w
  obtain ⟨h₁,h₂⟩ := estimate R (by positivity) zero_le_one hB hs hb hf hx 0
  simp only [pow_zero,mul_one] at h₁ h₂
  simp_rw [transfer_error]
  exact ⟨h₁,h₂.trans_eq (by unfold transferCost transferTail;ring)⟩

theorem transfer_moment (hB : 0 ≤ B) (hs : 0 < s) (hb : B/R.q ≤ s)
    (hg : ∀ w, ‖f w‖ ≤ (B/s)^links w) (j : ℕ) :
    Summable (fun w => ‖transfer L f w‖ * (size w:ℝ)^j) ∧
      (∑' w, ‖transfer L f w‖ * (size w:ℝ)^j) ≤ bound R j := by
  have hq := R.pos
  have hz : B/s ≤ R.q := (div_le_iff₀ hs).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hq).mp hb)
  have he (w) : ‖transfer L f w‖ * (size w:ℝ)^j ≤ mass L w * envelope R w * (size w:ℝ)^j := by
    rw [transfer,norm_mul,Complex.norm_of_nonneg (nonnegative L w)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hg w).trans
      ((pow_le_pow_left₀ (by positivity) hz _).trans (envelope_lower R w))) (nonnegative L w))
      (by positivity)
  have ht := (weighted R j).summable.of_nonneg_of_le
    (fun w => mul_nonneg (norm_nonneg _) (by positivity)) he
  exact ⟨ht,(ht.tsum_le_tsum he (weighted R j).summable).trans_eq (weighted R j).tsum_eq⟩

end Cluster

end Kpz.ThermalTransport.FiniteRow.Renewal
