import Kpz.ModeExclusion.PulseThin

/-!
# Quadratic envelope on a thin active row

The two extra powers of the scaled rapidity suffice for integration
against the fifth power in the time-dependent Green function.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ}


lemma thin_rate (hn : 0 < N) (he : 0 < ε) (hδ : ε ≤ δ) (hδ' : ε ≤ δ^2)
    (hb : b ≤ 2*ε*N) (hk : k ≤ δ^4*N^2) (v : ℝ) :
    smallRate N b (N*v) (2*k) ≤ 23*(δ*((ε+|v|)/ε))^2 := by
  have hd := he.trans_le hδ
  have h₁ : δ ≤ δ*((ε+|v|)/ε) :=
    le_mul_of_one_le_right hd.le ((one_le_div he).mpr (le_add_of_nonneg_right (abs_nonneg _)))
  have h₂ : |v| ≤ δ*((ε+|v|)/ε) :=
    (le_add_of_nonneg_left he.le).trans (le_trans
      (le_of_eq (mul_div_cancel₀ (ε+|v|) he.ne').symm)
      (mul_le_mul_of_nonneg_right hδ (by positivity)))
  have h₃ : (N*v)^2/(N^2+(N*v)^2) ≤ |v|^2 := by
    rw [sq_abs,div_le_iff₀ (by positivity),mul_pow]
    linarith only [mul_nonneg (sq_nonneg v) (show 0 ≤ N^2*v^2 by positivity)]
  have h₄ : √(2*((2*k:ℕ):ℝ)/N^2) ≤ 2*δ^2 := by
    rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨by positivity,by linarith only [hk]⟩
  have h₅ : 10*b/N ≤ 20*δ^2 :=
    (div_le_iff₀ hn).mpr (by linarith only [hb,mul_le_mul_of_nonneg_right hδ' hn.le])
  unfold smallRate
  linarith only [h₃,h₄,h₅,pow_le_pow_left₀ hd.le h₁ 2,pow_le_pow_left₀ (abs_nonneg _) h₂ 2]

def envelopeFactor (S : Kpz.LaxFamily.Setting n d) := √(460*varianceFactor S)

lemma envelopeFactor_pos (S : Kpz.LaxFamily.Setting n d) : 0 < envelopeFactor S := by
  have := varianceFactor_pos S
  unfold envelopeFactor
  positivity

def pulseEnvelope (S : Kpz.LaxFamily.Setting n d) (N ε δ : ℝ) (m : ℕ) (v : ℝ) :=
  envelopeFactor S * (N/√m) * δ * (ε+|v|)^2

lemma thin_envelope (S : Kpz.LaxFamily.Setting n d)
    (hn : 0 < N) (he : 0 < ε) (hδ : ε ≤ δ) (hδ' : ε ≤ δ^2)
    (hb₀ : 0 < b) (hb : b ≤ 2*ε*N) (hk : k ≤ δ^4*N^2) (hm : 1 ≤ m) (v : ℝ) :
    thinCost S N b (N*v) k m ≤ pulseEnvelope S N ε δ m v := by
  have hd := he.trans_le hδ
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc := varianceFactor_pos S
  have h₁ : b^2+(N*v)^2 ≤ 5*N^2*(ε+|v|)^2 := by
    have h₂ := pow_le_pow_left₀ he.le (le_add_of_nonneg_right (abs_nonneg v) : ε ≤ ε+|v|) 2
    have h₃ := pow_le_pow_left₀ (abs_nonneg v) (le_add_of_nonneg_left he.le : |v| ≤ ε+|v|) 2
    rw [sq_abs] at h₃
    linarith only [pow_le_pow_left₀ hb₀.le hb 2,mul_le_mul_of_nonneg_left h₂ (sq_nonneg N),
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg N)]
  have h₂ : (b/N)^2 ≤ (2*ε)^2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn).mpr hb) _
  have h₃ := thin_rate hn he hδ hδ' hb hk v
  rw [thinCost,pulseEnvelope,envelopeFactor,inv_mul_le_iff₀ hm',Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ varianceFactor S * (m:ℝ) by positivity)) h₂ (sq_nonneg _) (by positivity)) h₃
      (smallRate_nonneg hn hb₀ _ _) (by positivity)).trans_eq ?_
  simp only [mul_pow,div_pow,Real.sq_sqrt hm'.le,Real.sq_sqrt (by positivity : 0 ≤ 460*varianceFactor S)]
  field_simp
  ring

end Kpz.ModeExclusion.Quantum
