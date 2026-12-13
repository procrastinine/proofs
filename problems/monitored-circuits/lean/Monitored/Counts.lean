module

public import Monitored.Bonds
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.BigOperators

/-!
# Random counts in an exchangeable row

The number of occupied positions in a row determines its law when
permutations preserve probabilities. We work with the expectations
of functions of this number. Tests only need to agree on the support.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

abbrev Dist := (ℕ → ℝ) →ₗ[ℝ] ℝ

structure Law (P : Dist) (n : ℕ) : Prop where
  unit : P 1 = 1
  pos : ∀ f : ℕ → ℝ, (∀ k ≤ n, 0 ≤ f k) → 0 ≤ P f

def value (k : ℕ) : ℝ := k
def diff (f : ℕ → ℝ) (k : ℕ) : ℝ := f (k+1) - f k
def shift (f : ℕ → ℝ) (k : ℕ) : ℝ := f (k+1)
def ConvexTest (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ k, k+2 ≤ n → 0 ≤ diff (diff f) k

/-- Test after one more object, with success probability b k at count k. -/
def step (b f : ℕ → ℝ) (k : ℕ) := f k + b k * diff f k

def push (P : Dist) (b : ℕ → ℝ) : Dist where
  toFun f := P (step b f)
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext k
    simp [step, diff]
    ring
  map_smul' a f := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext k
    simp [step, diff]
    ring

def fixed (m : ℕ) : Dist where
  toFun f := f m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trial (p : ℝ) (f : ℕ → ℝ) := step (fun _ => p) f

/-- The binomial law, constructed by successive independent trials. -/
def bin (p : ℝ) : ℕ → Dist
  | 0 => fixed 0
  | n+1 => push (bin p n) (fun _ => p)

@[simp] theorem fixed_apply (m : ℕ) (f : ℕ → ℝ) : fixed m f = f m := rfl

@[simp] theorem bin_zero (p : ℝ) (f : ℕ → ℝ) : bin p 0 f = f 0 := rfl

theorem bin_succ (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin p (n+1) f = bin p n (trial p f) := by rw [bin]; rfl

theorem trial_eq (p : ℝ) (f : ℕ → ℝ) : trial p f = f + p • diff f := by
  ext k
  rfl

theorem trial_diff (p : ℝ) (f : ℕ → ℝ) : diff (trial p f) = trial p (diff f) := by
  ext k
  simp only [trial, step, diff]
  ring

theorem trial_shift (p : ℝ) (f : ℕ → ℝ) : shift (trial p f) = trial p (shift f) := rfl

theorem bin_step (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin p (n+1) f = bin p n f + p * bin p n (diff f) := by
  rw [bin_succ, trial_eq, map_add, map_smul, smul_eq_mul]

variable {n : ℕ} {P : Dist} {p : ℝ}

theorem Law.const (h : Law P n) (x : ℝ) : P (fun _ => x) = x := by
  have he : (fun _ : ℕ => x) = x • (1 : ℕ → ℝ) := by ext; simp
  rw [he, map_smul, h.unit, smul_eq_mul, mul_one]

theorem Law.mono (h : Law P n) {f g : ℕ → ℝ}
    (hh : ∀ k ≤ n, f k ≤ g k) : P f ≤ P g := by
  apply sub_nonneg.mp
  rw [← map_sub]
  exact h.pos _ fun k hk => sub_nonneg.mpr (hh k hk)

theorem Law.congr (h : Law P n) {f g : ℕ → ℝ}
    (hh : ∀ k ≤ n, f k = g k) : P f = P g :=
  le_antisymm (h.mono fun k hk => (hh k hk).le) (h.mono fun k hk => (hh k hk).ge)

theorem Law.push (h : Law P n) (b : ℕ → ℝ) {m : ℕ}
    (hn : n ≤ m) (hb : ∀ k ≤ n, 0 ≤ b k ∧ b k ≤ 1)
    (hm : ∀ k ≤ n, k = m → b k = 0) :
    Law (Row.push P b) m := by
  constructor
  · change P (step b 1) = 1
    rw [show step b 1 = 1 by ext; simp [step, diff], h.unit]
  · intro f hf
    apply h.pos (step b f)
    intro k hk
    have h₁ := hf k (hk.trans hn)
    rcases Nat.eq_or_lt_of_le (hk.trans hn) with e | e
    · simp [step, hm k hk e, h₁]
    · have h₂ := hf (k+1) e
      unfold step diff
      nlinarith [mul_nonneg (hb k hk).1 h₂, mul_nonneg (sub_nonneg.mpr (hb k hk).2) h₁]

theorem fixed_law {m : ℕ} (h : m ≤ n) : Law (fixed m) n :=
  ⟨rfl, fun _ hf => hf m h⟩

theorem bin_law (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) : Law (bin p n) n := by
  induction n with
  | zero => exact fixed_law le_rfl
  | succ n ih =>
    rw [bin]
    exact ih.push _ (by omega) (fun _ _ => ⟨hp, hp'⟩) (by intros; omega)

theorem bin_unit (p : ℝ) (n : ℕ) : bin p n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bin_step, ih, show diff 1 = 0 by ext; simp [diff], map_zero, mul_zero, add_zero]

theorem bin_mean (p : ℝ) (n : ℕ) : bin p n value = n * p := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [bin_step, ih, show diff value = 1 by ext; simp [diff, value], bin_unit]
    push_cast
    ring

/-- Size bias by successes. -/
theorem bin_success (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin p (n+1) (value * f) = (n+1:ℝ) * p * bin p n (shift f) := by
  induction n generalizing f with
  | zero => simp [bin_step, shift, value, diff]
  | succ n ih =>
    have he : trial p (value * f) = value * trial p f + p • shift f := by
      ext k
      simp [trial, step, shift, value, diff]
      ring
    rw [bin_succ, he, map_add, map_smul, smul_eq_mul, ih, trial_shift, ← bin_succ]
    push_cast
    ring

/-- Size bias by failures. -/
theorem bin_failure (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin p (n+1) (fun k : ℕ => (n+1-(k:ℝ)) * f k) = (n+1:ℝ) * (1-p) * bin p n f := by
  have he : (fun k : ℕ => (n+1-(k:ℝ)) * f k) = (n+1:ℝ) • f - value * f := by
    ext k
    simp [value, sub_mul]
  rw [he, map_sub, map_smul, smul_eq_mul, bin_success, bin_step]
  rw [show diff f = shift f - f by rfl, map_sub]
  ring

theorem bin_stein (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin p (n+1) (value * f) - (n+1:ℝ) * p * bin p (n+1) f =
      (n+1:ℝ)*p*(1-p)*bin p n (diff f) := by
  rw [bin_success, bin_step, show diff f = shift f - f by rfl, map_sub]
  ring

end Monitored.Row
