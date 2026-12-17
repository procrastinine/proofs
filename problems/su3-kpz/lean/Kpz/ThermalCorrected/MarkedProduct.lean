import Kpz.ThermalCorrected.Delayed

/-!
# Joining a marked component to an independent transfer

Both the scalar response and the first absolute moment obey
product bounds. In estimating a difference at small momentum
we keep the signed amplitude of the marked factor at zero.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

open Kpz.Setting

variable {p : I → ℂ} {l : I → ℤ} {A B C D k : ℝ}

variable {q : J → ℂ} {m : J → ℤ}

def amplitudes (p : I → ℂ) (q : J → ℂ) (i : I × J) := p i.1 * q i.2

def delays (l : I → ℤ) (m : J → ℤ) (i : I × J) := l i.1 + m i.2

namespace Delayed

variable (hp : Delayed p l A B) (hq : Delayed q m C D)
include hp hq

theorem product : Delayed (amplitudes p q) (delays l m) (A*C) (B*C+A*D) := by
  have h₁ := independent (fun i => norm_nonneg (p i)) (fun j => norm_nonneg (q j))
    hp.abs.hasSum hq.abs.hasSum
  have h₂ := independent (p:=fun i => ‖p i‖ * (↑(l i).natAbs:ℝ))
    (fun i => by positivity) (fun j => norm_nonneg (q j)) hp.length.hasSum hq.abs.hasSum
  have h₃ := independent (q:=fun j => ‖q j‖ * (↑(m j).natAbs:ℝ))
    (fun i => norm_nonneg (p i)) (fun j => by positivity) hp.abs.hasSum hq.length.hasSum
  have he (z : I × J) : ‖amplitudes p q z‖ * (↑(delays l m z).natAbs:ℝ) ≤
      ‖p z.1‖ * (↑(l z.1).natAbs:ℝ) * ‖q z.2‖ +
      ‖p z.1‖ * (‖q z.2‖ * (↑(m z.2).natAbs:ℝ)) := by
    rw [amplitudes,delays,norm_mul]
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (↑(l z.1).natAbs:ℝ) + ↑(m z.2).natAbs) (by positivity)).trans_eq ?_
    · exact_mod_cast Int.natAbs_add_le (l z.1) (m z.2)
    · ring
  have ht := (h₂.add h₃).summable.of_nonneg_of_le (fun _ => by positivity) he
  refine ⟨hp.abs.mul_norm hq.abs,ht,?_,?_⟩
  · simp only [amplitudes,norm_mul]
    exact h₁.tsum_eq.trans_le (mul_le_mul hp.mass hq.mass (tsum_nonneg fun _ => norm_nonneg _)
      hp.mass_nonneg)
  · refine (ht.tsum_le_tsum he (h₂.add h₃).summable).trans
      ((h₂.add h₃).tsum_eq.trans_le ?_)
    exact add_le_add (mul_le_mul hp.moment hq.mass (tsum_nonneg fun _ => norm_nonneg _)
      hp.moment_nonneg) (mul_le_mul hp.mass hq.moment (tsum_nonneg fun _ => by positivity)
        hp.mass_nonneg)

theorem response_mul (k : ℝ) :
    response (amplitudes p q) (delays l m) k = response p l k * response q m k := by
  have ha := hp.response_absolute k
  have hb := hq.response_absolute k
  refine ((ha.of_norm.hasSum.mul hb.of_norm.hasSum
    (ha.mul_norm hb).of_norm).congr_fun (g:=fun z => ph k (delays l m z)*amplitudes p q z)
      ?_).tsum_eq
  intro z
  rw [amplitudes,delays,ph_add]
  ring

theorem finite_product (k : ℝ) {N : ℕ} (hn : 0 < N) :
    ‖finite (amplitudes p q) (delays l m) k N - (∑' i, p i)*(∑' j, q j)‖ ≤
      (B*C+A*D)/N + |k| * (B*C+‖∑' i, p i‖*D) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
      (response (amplitudes p q) (delays l m) k) _).trans
    (add_le_add ((hp.product hq).finite_lag k hn) ?_)
  rw [hp.response_mul hq k]
  have he : response p l k * response q m k - (∑' i, p i) * (∑' j, q j) =
      (response p l k - ∑' i, p i)*response q m k +
      (∑' i, p i)*(response q m k - ∑' j, q j) := by ring
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (hp.response_lag _) (hq.response_bound _) (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) hp.moment_nonneg))
    (mul_le_mul_of_nonneg_left (hq.response_lag _) (norm_nonneg _))).trans_eq (by ring)

end Delayed
end Kpz.ThermalTransport.FiniteRow.Renewal
