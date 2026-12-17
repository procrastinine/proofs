import Kpz.ThermalCorrected.SignedGap

/-!
# Fourier series indexed by renewal configurations

The lag of a configuration is the distance between its observations.
It may be negative at a mark. Keeping the lag with each weight lets
us estimate the finite wave first, before summing by common lag.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

open Kpz.Setting

variable {p : I → ℂ} {l : I → ℤ} {A B C D k : ℝ}

structure Delayed (p : I → ℂ) (l : I → ℤ) (A B : ℝ) : Prop where
  abs : Summable (fun i => ‖p i‖)
  length : Summable (fun i => ‖p i‖ * (↑(l i).natAbs:ℝ))
  mass : ∑' i, ‖p i‖ ≤ A
  moment : ∑' i, ‖p i‖ * (↑(l i).natAbs:ℝ) ≤ B

def response (p : I → ℂ) (l : I → ℤ) (k : ℝ) := ∑' i, ph k (l i)*p i

def finite (p : I → ℂ) (l : I → ℤ) (k : ℝ) (N : ℕ) :=
  ∑' i, (cN N (l i):ℂ)*(ph k (l i)*p i)/(N:ℂ)

lemma phase_lag (k : ℝ) (m : ℤ) : ‖ph k m-1‖ ≤ |k| * (↑m.natAbs:ℝ) := by
  rw [ph,show -(Complex.I*k*m) = Complex.I * ((-(k*(m:ℝ)):ℝ):ℂ) by push_cast;ring]
  have hm : |(m:ℝ)| = ↑m.natAbs := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  simpa only [Real.norm_eq_abs,abs_neg,abs_mul,hm] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:= -(k*m))

namespace Delayed

variable (h : Delayed p l A B)
include h

lemma mass_nonneg : 0 ≤ A := (tsum_nonneg fun _ => norm_nonneg _).trans h.mass

lemma moment_nonneg : 0 ≤ B := (tsum_nonneg fun _ => by positivity).trans h.moment

lemma mono (ha : A ≤ C) (hb : B ≤ D) : Delayed p l C D :=
  ⟨h.abs,h.length,h.mass.trans ha,h.moment.trans hb⟩

lemma response_absolute (k : ℝ) : Summable (fun i => ‖ph k (l i)*p i‖) := by
  simpa only [norm_mul,norm_ph,one_mul] using! h.abs

lemma response_bound (k : ℝ) : ‖response p l k‖ ≤ A := by
  refine (norm_tsum_le_tsum_norm (h.response_absolute k)).trans ?_
  simpa only [norm_mul,norm_ph,one_mul] using! h.mass

lemma response_lag (k : ℝ) : ‖response p l k - ∑' i, p i‖ ≤ |k| *B := by
  rw [response,← (h.response_absolute k).of_norm.tsum_sub h.abs.of_norm]
  have hs := ((h.response_absolute k).of_norm.sub h.abs.of_norm).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_
    (h.length.mul_left |k|)).trans ?_)
  · intro i
    rw [show ph k (l i)*p i - p i = (ph k (l i)-1)*p i by rw [sub_mul,one_mul],
      norm_mul,mul_comm ‖p i‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (phase_lag k _) (norm_nonneg _)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h.moment (abs_nonneg _)


omit h in
lemma finite_term (k : ℝ) (N : ℕ) (i : I) :
    ‖(cN N (l i):ℂ)*(ph k (l i)*p i)/(N:ℂ)‖ ≤ ‖p i‖ := by
  rw [norm_div,norm_mul,norm_mul,norm_ph,one_mul,Complex.norm_natCast,Complex.norm_natCast]
  by_cases hn : N = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity),mul_comm ‖p i‖]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cN_le N (l i)) (norm_nonneg _)

lemma finite_absolute (k : ℝ) (N : ℕ) :
    Summable fun i => ‖(cN N (l i):ℂ)*(ph k (l i)*p i)/(N:ℂ)‖ := by
  refine h.abs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
  exact finite_term k N i

lemma finite_lag (k : ℝ) {N : ℕ} (hn : 0 < N) :
    ‖finite p l k N - response p l k‖ ≤ B/N := by
  rw [norm_sub_rev,finite,response,← (h.response_absolute k).of_norm.tsum_sub
    (h.finite_absolute k N).of_norm]
  have hs := ((h.response_absolute k).of_norm.sub (h.finite_absolute k N).of_norm).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_
    (h.length.div_const (N:ℝ))).trans ?_)
  · intro i
    let x := ph k (l i)*p i
    have hv : x - (cN N (l i):ℂ)*x/(N:ℂ) = ((N:ℂ)-cN N (l i))*x/N := by
      rw [sub_mul,sub_div,mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]
    rw [hv,norm_div,norm_mul,Complex.norm_natCast,
      ← Complex.ofReal_natCast,← Complex.ofReal_natCast (cN N _),← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (sub_nonneg.mpr (by exact_mod_cast cN_le N (l i)))]
    have h₁ : (N:ℝ) - cN N (l i) ≤ (↑(l i).natAbs:ℝ) := by
      rw [sub_le_iff_le_add',← Nat.cast_add]
      exact_mod_cast cN_ge N (l i)
    have h₂ : ‖x‖ = ‖p i‖ := by unfold x; rw [norm_mul,norm_ph,one_mul]
    rw [h₂,mul_comm ‖p i‖]
    gcongr
  · rw [tsum_div_const]
    exact div_le_div_of_nonneg_right h.moment (by positivity)

end Delayed

end Kpz.ThermalTransport.FiniteRow.Renewal
