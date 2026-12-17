import Kpz.YangianCorrected.SpecializeRTT

/-!
# Clearing each spectral denominator

After substitution the recurrence for the tail involves only a
polynomial of degree one. In particular the two leading linear
terms may coincide. We need no separation of the two slopes.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental
open Finset PowerSeries
variable {A : Type*} [Ring A] [Algebra ℂ A]

def pole (s : ℕ) (c : ℂ) : PowerSeries A :=
  ((s:ℂ)*Complex.I) • 1 - c • X

theorem pole_central (s : ℕ) (c : ℂ) : Central (pole (A:=A) s c) := by
  intro M
  rw [pole,sub_mul,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    one_mul,mul_one,X_mul]

theorem argument_power {s : ℕ} (hs : 0 < s) (c : ℂ) (k : ℕ) :
    pole s c * Jet.argument s c ^ (k+1) = X * Jet.argument s c ^ k := by
  have hh : constantCoeff (C ((s:ℂ)*Complex.I) - C c * X) ≠ 0 := by
    have h0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [h0]
  rw [pow_succ',← mul_assoc]
  congr 1
  rw [pole,smul_eq_C_mul,smul_eq_C_mul,mul_one,Jet.argument,mul_left_comm,
    PowerSeries.mul_inv_cancel _ hh,mul_one]

theorem argument_coefficient {s : ℕ} (hs : 0 < s) (c : ℂ) (n k : ℕ) :
    ((s:ℂ)*Complex.I) * coeff (n+1) (Jet.argument s c ^ (k+1)) -
    c * coeff n (Jet.argument s c ^ (k+1)) =
      coeff n (Jet.argument s c ^ k) := by
  have hh := congrArg (coeff (n+1)) (argument_power hs c k)
  simpa only [pole,sub_mul,smul_mul_assoc,one_mul,map_sub,coeff_smul,coeff_succ_X_mul,
    smul_eq_mul] using hh

theorem substitute_trunc (s : ℕ) (c : ℂ) (M : ℕ → A) {n L : ℕ} (hn : n ≤ L) :
    coeff n (substitute s c M - C (M 0)) =
      ∑ i ∈ range L, (coeff n (Jet.argument s c ^ (i+1)) * ((2:ℂ)⁻¹)^(i+1)) • M (i+1) := by
  rw [map_sub,substitute,coeff_mk,sum_range_succ',pow_zero,pow_zero,mul_one]
  have he : coeff n (1 : PowerSeries ℂ) • M 0 = coeff n (C (M 0)) := by
    rw [coeff_one,coeff_C]
    split <;> simp
  rw [he,add_sub_cancel_right]
  refine sum_subset (range_mono hn) fun i _ hi => ?_
  have hlt : n < i+1 := by simp only [mem_range] at hi; omega
  rw [Jet.argument_zero s c hlt,zero_mul,zero_smul]

theorem substitute_tail {s : ℕ} (hs : 0 < s) (c : ℂ) (M : ℕ → A) :
    X * substitute s c (tail M) =
      2 * pole s c * (substitute s c M - C (M 0)) := by
  ext n
  cases n with
  | zero =>
    have hh : coeff 0 (substitute s c M - C (M 0)) = 0 := by
      rw [substitute_trunc _ _ _ le_rfl,sum_range_zero]
    rw [coeff_zero_X_mul,coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply (substitute s c M - C (M 0)),hh,mul_zero]
  | succ n =>
    rw [coeff_succ_X_mul,mul_assoc,two_mul,pole,sub_mul,smul_mul_assoc,one_mul,smul_mul_assoc,
      map_add,map_sub,coeff_smul,coeff_smul,coeff_succ_X_mul,substitute_trunc _ _ _ le_rfl,
      substitute_trunc _ _ _ (Nat.le_succ n),substitute,coeff_mk]
    simp only [tail,smul_sum,smul_smul,← sum_sub_distrib,← sum_add_distrib,← sub_smul,← add_smul]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [← argument_coefficient hs c n i,pow_succ]
    ring

theorem clear_denominators {a a' b b' x d e p : A}
    (hx : Central x) (hd : Central d) (he : Central e)
    (ha : x*a' = 2*d*(a-1)) (hb : x*b' = 2*e*(b-1))
    (h : BilinearRTT (2*p) a a' b b') :
    a*b*(e-d-x*p) = (e-d-x*p)*(b*a) := by
  have left (y y' z r : A) (hy : x*y' = 2*r*(y-1)) (hr : Central r) :
      x*(z*y') = 2*r*(z*(y-1)) := by
    rw [← mul_assoc,hx z,mul_assoc,hy]
    linear_combination (norm := noncomm_ring) -2 * hr z * (y-1)
  have right (y y' z r : A) (hy : x*y' = 2*r*(y-1)) :
      x*(y'*z) = 2*r*((y-1)*z) := by rw [← mul_assoc,hy,mul_assoc]
  unfold BilinearRTT at h
  have hc := congrArg (x * ·) h
  simp only [mul_sub x,left b b' a e hb he,left a a' b d ha hd,right a a' b d ha,
    right b b' a e hb] at hc
  apply twice_cancel
  linear_combination (norm := noncomm_ring)
    hc - 2 * he (a*b) + 2 * hd (a*b) + 2 * hx (a*b) * p

variable {q j : Triple A} {M : ℕ → Block A}

def exchangePolynomial (s t : ℕ) (c d : ℂ) : PowerSeries (Block (Block A)) :=
  pole t d - pole s c - X * C swap

theorem Solution.exchange (hm : Solution q j M) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (c d : ℂ) :
    substitute s c (first ∘ M) * substitute t d (other ∘ M) * exchangePolynomial s t c d =
      exchangePolynomial s t c d * (substitute t d (other ∘ M) * substitute s c (first ∘ M)) := by
  have h₁ := substitute_tail hs c (first ∘ M)
  have h₂ := substitute_tail ht d (other ∘ M)
  rw [Function.comp_apply,hm.base,first,scalar_one,map_one] at h₁
  rw [Function.comp_apply,hm.base,other,map_one,map_one] at h₂
  have he := hm.substituted s t c d
  rw [map_mul,map_ofNat] at he
  exact clear_denominators (fun _ => X_mul) (pole_central _ _) (pole_central _ _) h₁ h₂ he

theorem exchange_adjacent (s : ℕ) (c : ℂ) :
    exchangePolynomial (A:=A) s s c (c+1) = -(X * C (1+swap)) := by
  rw [exchangePolynomial,pole,pole,add_smul,one_smul,map_add,map_one,mul_add,mul_one]
  abel

theorem Solution.adjacent (hm : Solution q j M) {s : ℕ} (hs : 0 < s) (c : ℂ) :
    substitute s c (first ∘ M) * substitute s (c+1) (other ∘ M) * C (1+swap) =
      C (1+swap) * (substitute s (c+1) (other ∘ M) * substitute s c (first ∘ M)) := by
  have he := hm.exchange hs hs c (c+1)
  rw [exchange_adjacent,mul_neg,neg_mul,neg_inj,← mul_assoc,← X_mul,mul_assoc,
    mul_assoc X] at he
  exact X_mul_cancel he

end Kpz.Yangian.Corrected.Fundamental
