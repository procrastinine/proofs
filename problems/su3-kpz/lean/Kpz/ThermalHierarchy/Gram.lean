module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# A finite sum of squares for the trace Hessian

The Taylor series of each edge in the tensor graph is a Lorentzian.
After shifting derivatives between indices the factorial matrix admits
a triangular factorization by Vandermonde's identity. Its last square
alone gives a lower bound in terms of the highest nonzero coefficient.
Number the flows starting at zero (the exchange flow).
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped ComplexConjugate

namespace Kpz.ThermalHierarchy.Gram

theorem factorial_sum (i j n : ℕ) (h : j ≤ n) :
    ∑ k ∈ range (n+1), i.choose k * j.choose k * i.factorial * j.factorial =
      (i+j).factorial := by
  rw [← sum_mul,← sum_mul,← Nat.add_choose_mul_factorial_mul_factorial]
  congr 2
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← sum_subset (range_mono (Nat.succ_le_succ h)) (by
    intro k _ hk
    simp only [mem_range, not_lt] at hk
    simp [Nat.choose_eq_zero_of_lt (show j < k by omega)])]
  exact sum_congr rfl fun k hk => by rw [Nat.choose_symm (mem_range_succ_iff.mp hk)]

/-- The inverse half-gap r of a Casimir edge is positive. -/
def phase (r : ℝ) (j : ℕ) : ℂ := ((r:ℂ)*I)^j

def kernel (r : ℝ) (i j : ℕ) : ℝ :=
  ((i+j).factorial:ℝ) * (-1)^j * (phase r (i+j)).re

def entry (r : ℝ) (i k : ℕ) : ℂ := (i.choose k:ℂ) * i.factorial * phase r i

lemma phase_mul (r : ℝ) (i j : ℕ) :
    phase r i * conj (phase r j) = (-1:ℂ)^j * phase r (i+j) := by
  rw [phase,phase,phase,map_pow,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,neg_eq_neg_one_mul,mul_pow,pow_add]
  ring

theorem factor (r : ℝ) (i j n : ℕ) (h : j ≤ n) :
    kernel r i j = ∑ k ∈ range (n+1), (entry r i k * conj (entry r j k)).re := by
  rw [← Complex.re_sum]
  have hf : ∑ k ∈ range (n+1), entry r i k * conj (entry r j k) =
      ((i+j).factorial:ℂ) * (phase r i * conj (phase r j)) := by
    rw [← factorial_sum i j n h, Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    simp only [entry,map_mul,map_natCast,Nat.cast_mul]
    ring
  rw [hf,phase_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_neg,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  rfl

def quadratic (A : ℕ → ℕ → ℝ) (c : ℕ →₀ ℝ) :=
  ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * A i j

def column (r : ℝ) (c : ℕ →₀ ℝ) (k : ℕ) :=
  ∑ i ∈ c.support, (c i:ℂ) * entry r i k

theorem square (r : ℝ) (c : ℕ →₀ ℝ) (k : ℕ) :
    normSq (column r c k) =
      ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * (entry r i k * conj (entry r j k)).re := by
  rw [← Complex.ofReal_re (normSq _),← Complex.mul_conj]
  simp only [column,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,
    Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul, Complex.ofReal_mul]
  congr 1
  ring

theorem squares (r : ℝ) (c : ℕ →₀ ℝ) (n : ℕ) (hn : ∀ j ∈ c.support, j ≤ n) :
    quadratic (kernel r) c = ∑ k ∈ range (n+1), normSq (column r c k) := by
  simp_rw [square]
  unfold quadratic
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun j hj => ?_
  rw [factor r i j n (hn j hj), mul_sum]

theorem last_column (r : ℝ) (c : ℕ →₀ ℝ) {n : ℕ} (hn : ∀ j ∈ c.support, j ≤ n)
    (hc : c n ≠ 0) : column r c n = (c n:ℂ) * n.factorial * phase r n := by
  unfold column
  rw [sum_eq_single_of_mem n (Finsupp.mem_support_iff.mpr hc)]
  · simp [entry,mul_assoc]
  intro j hj hne
  simp [entry,Nat.choose_eq_zero_of_lt (lt_of_le_of_ne (hn j hj) hne)]

theorem lower (r : ℝ) (c : ℕ →₀ ℝ) {n : ℕ} (hn : ∀ j ∈ c.support, j ≤ n)
    (hc : c n ≠ 0) :
    (c n * n.factorial * r^n)^2 ≤ quadratic (kernel r) c := by
  rw [squares r c n hn]
  refine le_trans (b := normSq (column r c n)) ?_
    (single_le_sum (f := fun k => normSq (column r c k))
      (fun _ _ => normSq_nonneg _) (mem_range.mpr (Nat.lt_succ_self n)))
  rw [last_column r c hn hc]
  simp only [phase,map_mul,map_pow,Complex.normSq_I,Complex.normSq_ofReal,
    ← Complex.ofReal_natCast]
  apply le_of_eq
  ring

theorem positive {r : ℝ} (hr : 0 < r) {c : ℕ →₀ ℝ} (hc : c ≠ 0) :
    0 < quadratic (kernel r) c := by
  have hs := Finsupp.support_nonempty_iff.mpr hc
  let n := c.support.max' hs
  have ht : c n ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem c.support hs)
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ht hf)
    (pow_ne_zero n hr.ne'))) (lower r c (fun j hj => le_max' _ j hj) ht)

theorem shift (r : ℝ) (i j : ℕ) : kernel r i (j+1) = -kernel r (i+1) j := by
  simp only [kernel, Nat.add_right_comm i 1 j, ← Nat.add_assoc, pow_succ]
  ring

variable {ι : Type*} [Fintype ι] {w r : ι → ℝ} {A : ℕ → ℕ → ℝ}

/-- A finite mixture of Casimir edges. In each row the coefficient of
degree m in 1/(1+r²z²) is the real part of (ir)^m. -/
structure Spectrum (A : ℕ → ℕ → ℝ) (w r : ι → ℝ) : Prop where
  weight : ∀ e, 0 ≤ w e
  nontrivial : ∃ e, 0 < w e
  gap : ∀ e, 0 < r e
  boost : ∀ i j, A i (j+1) = - A (i+1) j
  trace : ∀ i, A i 0 = (i.factorial:ℝ) * ∑ e, w e * (phase (r e) i).re

theorem Spectrum.entry_eq (h : Spectrum A w r) (i j : ℕ) :
    A i j = ∑ e, w e * kernel (r e) i j := by
  induction j generalizing i with
  | zero =>
    rw [h.trace,mul_sum]
    apply sum_congr rfl
    intro e _
    simp [kernel]
    ring
  | succ j ih =>
    rw [h.boost,ih,← sum_neg_distrib]
    simp only [shift,mul_neg]

theorem Spectrum.identity (h : Spectrum A w r) (c : ℕ →₀ ℝ) :
    quadratic A c = ∑ e, w e * quadratic (kernel (r e)) c := by
  simp only [quadratic, h.entry_eq, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  ring

theorem Spectrum.bound (h : Spectrum A w r) (c : ℕ →₀ ℝ) {n : ℕ}
    (hn : ∀ j ∈ c.support, j ≤ n) (hc : c n ≠ 0) :
    ∑ e, w e * (c n * n.factorial * (r e)^n)^2 ≤ quadratic A c := by
  rw [h.identity]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (lower _ c hn hc) (h.weight e)

theorem Spectrum.pos (h : Spectrum A w r) {c : ℕ →₀ ℝ} (hc : c ≠ 0) :
    0 < quadratic A c := by
  rw [h.identity]
  refine sum_pos' (fun e _ => mul_nonneg (h.weight e) (positive (h.gap e) hc).le) ?_
  obtain ⟨e,he⟩ := h.nontrivial
  exact ⟨e,mem_univ _,mul_pos he (positive (h.gap e) hc)⟩

end Kpz.ThermalHierarchy.Gram
