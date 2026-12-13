module

public import Kpz.Profile.WavePainleveDigits
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic.Positivity

/-!
# Arithmetic of polynomial certificates

For each expression we keep an upper bound on its degree, a coarse
coefficient bound and its value at 2ᵇ. Once the expression is formed,
the digit test gives a much better bound on the full unit interval.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

open Polynomial

structure Code where
  degree : ℕ
  bound : ℕ
  value : ℤ

namespace Code

def const (v : ℤ) : Code := ⟨0,v.natAbs,v⟩

def indet (b : ℕ) : Code := ⟨1,1,↑(2^b:ℕ)⟩

instance : Add Code := ⟨fun c d =>
  ⟨max c.degree d.degree,c.bound + d.bound,c.value + d.value⟩⟩

instance : Sub Code := ⟨fun c d =>
  ⟨max c.degree d.degree,c.bound + d.bound,c.value - d.value⟩⟩

instance : Mul Code := ⟨fun c d =>
  ⟨c.degree + d.degree,(c.degree+d.degree+1) * (c.bound*d.bound),c.value*d.value⟩⟩

structure Represents (b : ℕ) (c : Code) (p : ℤ[X]) : Prop where
  deg : p.natDegree ≤ c.degree
  coeff : ∀ i, |p.coeff i| ≤ (c.bound:ℤ)
  eval : p.eval ↑(2^b:ℕ) = c.value

variable {p q : ℤ[X]} {b : ℕ} {c d : Code}

lemma represents_const (b : ℕ) (v : ℤ) : Represents b (const v) (C v) := by
  refine ⟨by simp,?_,by simp [const]⟩
  intro i
  simp only [coeff_C, const, Int.natCast_natAbs]
  split <;> simp

lemma represents_indet (b : ℕ) : Represents b (indet b) X := by
  refine ⟨by simp [indet],?_,by simp [indet]⟩
  intro i
  simp only [coeff_X, indet, Nat.cast_one]
  split <;> simp

lemma Represents.add (hc : Represents b c p) (hd : Represents b d q) :
    Represents b (c+d) (p+q) := by
  refine ⟨natDegree_add_le _ _ |>.trans (max_le_max hc.deg hd.deg),?_,?_⟩
  · intro i
    change _ ≤ ((c.bound+d.bound:ℕ):ℤ)
    rw [coeff_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hc.coeff _) (hd.coeff _))
  rw [eval_add,hc.eval,hd.eval]
  rfl

lemma Represents.sub (hc : Represents b c p) (hd : Represents b d q) :
    Represents b (c-d) (p-q) := by
  refine ⟨natDegree_sub_le _ _ |>.trans (max_le_max hc.deg hd.deg),?_,?_⟩
  · intro i
    change _ ≤ ((c.bound+d.bound:ℕ):ℤ)
    rw [coeff_sub,Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (hc.coeff _) (hd.coeff _))
  rw [eval_sub,hc.eval,hd.eval]
  rfl

lemma Represents.mul (hc : Represents b c p) (hd : Represents b d q) :
    Represents b (c*d) (p*q) := by
  have hm := natDegree_mul_le_of_le hc.deg hd.deg
  refine ⟨hm,?_,?_⟩
  · intro i
    by_cases hi : i ≤ c.degree + d.degree
    · change _ ≤ (((c.degree+d.degree+1) * (c.bound*d.bound) : ℕ):ℤ)
      rw [coeff_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ Finset.antidiagonal i, (c.bound:ℤ)*d.bound := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hc.coeff _) (hd.coeff _) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
            rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,
              Nat.cast_mul,Nat.cast_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hi 1)
              (by positivity)
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hm (not_le.mp hi)), abs_zero]
    exact Nat.cast_nonneg _
  rw [eval_mul,hc.eval,hd.eval]
  rfl

def check (b H : ℕ) (c : Code) : Bool :=
  Digits.check b (c.degree+1) H c.bound c.value

theorem Represents.uniform {H : ℕ} (hc : Represents b c p)
    (he : check b H c = true) {x : ℝ} (hx : |x| ≤ 1) :
    |aeval x p| ≤ ((c.degree+1)*H:ℕ) := by
  have hu := Digits.bound hc.eval hc.coeff he
  rw [aeval_def,eval₂_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (p.natDegree+1), (H:ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := hu i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ hc.deg))
      rw [abs_mul,abs_pow,algebraMap_int_eq,Int.coe_castRingHom]
      refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans ?_
      change |(p.coeff i : ℝ)| ≤ (H:ℝ)
      rw [← Int.cast_abs]
      exact_mod_cast h
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hc.deg)
        (Nat.cast_nonneg _)

end Code

end Kpz.Profile.Painleve
