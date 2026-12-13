module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Certifying small residuals of integer polynomials

At a large power of two a polynomial fits into an integer, one signed
coefficient per digit. To test a much smaller bound on all coefficients,
shift each digit by the proposed tolerance and mask the high bits. The
initial coarse bound rules out a carry hiding a large coefficient.
-/

@[expose] public section

namespace Kpz.Profile.Painleve.Digits

open Polynomial

def ones (B n : ℕ) : ℕ := (B ^ n - 1) / (B - 1)

lemma ones_succ {B : ℕ} (hb : 2 ≤ B) (n : ℕ) :
    ones B (n+1) = 1 + B * ones B n := by
  unfold ones
  rw [← Nat.geomSum_eq hb, ← Nat.geomSum_eq hb, geom_sum_succ, add_comm]

private lemma split {b H n u : ℕ} (hb : 2 ≤ 2 ^ b) (hh : H < 2 ^ b)
    (he : u &&& H * ones (2 ^ b) (n+1) = u) :
    u % 2 ^ b ≤ H ∧ (u / 2 ^ b &&& H * ones (2 ^ b) n) = u / 2 ^ b := by
  have he' : H * ones (2 ^ b) (n+1) = H + 2 ^ b * (H * ones (2 ^ b) n) := by
    rw [ones_succ hb, mul_add, mul_one, mul_left_comm]
  rw [he'] at he
  constructor
  · have h := congrArg (fun z => z % 2 ^ b) he
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh] at h
    exact h.ge.trans Nat.and_le_right
  · have h := congrArg (fun z => z / 2 ^ b) he
    rwa [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hh, zero_add] at h

private lemma recover {u B H : ℕ} {c v : ℤ}
    (hb : 2 ≤ B) (hu : u % B ≤ 2*H) (hc : |c| + 2*(H:ℤ) < B)
    (he : (u:ℤ) = c + ↑H + ↑B * v) :
    |c| ≤ (H:ℤ) ∧ ↑(u / B) = v := by
  have hd : ((u%B:ℕ):ℤ) + ↑B * ↑(u/B) = (u:ℤ) := by exact_mod_cast Nat.mod_add_div u B
  have hh : ((u%B:ℕ):ℤ) ≤ 2*(H:ℤ) := by exact_mod_cast hu
  have hB : (0:ℤ) < B := by omega
  have hv : ((u/B:ℕ):ℤ) = v := by
    rcases lt_trichotomy ((u/B:ℕ):ℤ) v with h|h|h
    · have h' := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h) hB.le
      linarith only [h',hd,he,hh,neg_le_abs c,hc]
    · exact h
    have h' := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h) hB.le
    linarith only [h',hd,he,le_abs_self c,hc, Nat.cast_nonneg (α:=ℤ) (u%B),
      Nat.cast_nonneg (α:=ℤ) H]
  rw [hv] at hd
  exact ⟨abs_le.mpr (by constructor <;> omega),hv⟩

private theorem coeff_bound {b H n u : ℕ} {p : ℤ[X]}
    (hb : 2 ≤ 2 ^ b) (hh : 2 * H < 2 ^ b)
    (hc : ∀ i, |p.coeff i| + 2*(H:ℤ) < ↑(2 ^ b:ℕ))
    (he : (u:ℤ) = p.eval ↑(2^b:ℕ) + ↑H * ↑(ones (2^b) n))
    (hm : u &&& (2*H-1) * ones (2 ^ b) n = u) :
    ∀ i < n, |p.coeff i| ≤ (H:ℤ) := by
  induction n generalizing p u with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl,hr⟩ := split hb (by omega) hm
    have h₀ : p.eval ↑(2^b:ℕ) = p.coeff 0 + ↑(2^b:ℕ) * p.divX.eval ↑(2^b:ℕ) := by
      conv => lhs; rw [← divX_mul_X_add p]
      rw [eval_add,eval_mul,eval_X,eval_C,mul_comm,add_comm]
    have hu : (u:ℤ) = p.coeff 0 + ↑H + ↑(2^b:ℕ) *
        (p.divX.eval ↑(2^b:ℕ) + ↑H * ↑(ones (2^b) n)) := by
      rw [he,h₀,ones_succ hb,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
      ring
    obtain ⟨hs,ht⟩ := recover hb (hl.trans (Nat.sub_le _ _)) (hc 0) hu
    intro i hi
    cases i with
    | zero => exact hs
    | succ i =>
      rw [← coeff_divX]
      exact ih (fun j => by rw [coeff_divX]; exact hc _) ht hr i (by omega)

/-- Each block is shifted by H. With H a power of two, the mask below
keeps the bits representing precisely the integers from 0 to 2H−1. -/
def check (b n H M : ℕ) (v : ℤ) : Bool :=
  let z := v + (H:ℤ) * ↑(ones (2^b) n)
  decide (2 ≤ 2 ^ b ∧ M + 2*H < 2 ^ b ∧ 0 ≤ z) &&
    (z.toNat &&& (2*H-1) * ones (2 ^ b) n == z.toNat)

theorem bound {b n H M : ℕ} {p : ℤ[X]} {v : ℤ}
    (he : p.eval ↑(2^b:ℕ) = v) (hc : ∀ i, |p.coeff i| ≤ (M:ℤ))
    (hs : check b n H M v = true) : ∀ i < n, |p.coeff i| ≤ (H:ℤ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  rcases hs with ⟨⟨hb,hh,hz⟩,hm⟩
  refine coeff_bound hb (by omega) (fun i => ?_) ?_ hm
  · exact lt_of_le_of_lt (add_le_add_left (hc i) _) (by exact_mod_cast hh)
  rw [he, Int.toNat_of_nonneg hz]

end Kpz.Profile.Painleve.Digits
