module

public import Mbl.Heisenberg.Thermal.Slice

/-!
# Decay faster than every inverse power

At k iterations use approximation radius m proportional to k. This
offsets the growth in the test norms and gives an exponential in k
at a separation quadratic in k. Only inverse powers are needed below.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ : Finset ℤ} {P A B C : Op Λ} {L M : ℝ}
    {p : ℤ} {r d : ℕ} {family : Set (Op Λ)}

/-- A scalar bound used to convert exponential estimates to powers. -/
theorem power_exp {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ((n:ℝ)+1)^j * Real.exp (-(n:ℝ) * a) ≤ D := by
  refine ⟨↑j.factorial * Real.exp a / a^j,by positivity,fun n => ?_⟩
  have ht := Real.pow_div_factorial_le_exp (((n:ℝ)+1)*a) (by positivity) j
  rw [mul_pow,div_le_iff₀ (by positivity),add_mul,one_mul,Real.exp_add] at ht
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private def stride (M : ℝ) := ⌈8 * expansion M⌉₊ + 1

private lemma choose_depth (M : ℝ) (d : ℕ) :
    ∃ k : ℕ, k*(2*(stride M*k)+6) ≤ d ∧
      (d:ℝ)+1 ≤ (2*(stride M:ℝ)+6) * ((k:ℝ)+1)^2 := by
  let e := fun k => k*(2*(stride M*k)+6) ≤ d
  let : DecidablePred e := fun _ => Nat.decLe _ d
  let k := Nat.findGreatest e d
  have hk : e k := Nat.findGreatest_spec (Nat.zero_le d) (by simp [e])
  have ht : ¬e (k+1) := by
    intro h
    have hb : k+1 ≤ d := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*(stride M*(k+1))+6)).trans h
    exact Nat.findGreatest_is_greatest (show k < k+1 by omega) hb h
  refine ⟨k,hk,?_⟩
  unfold e at ht
  have hw : d+1 ≤ (k+1)*(2*(stride M*(k+1))+6) := by omega
  have hh : (d:ℝ)+1 ≤ ((k:ℝ)+1)*(2*((stride M:ℝ)*(k+1))+6) := by exact_mod_cast hw
  exact hh.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

private lemma choice_bound (hM : 1 ≤ M) (k : ℕ) :
    (8*expansion M)^k * Real.exp (-(↑(stride M*k):ℝ)) ≤ Real.exp (-(k:ℝ)*fraction M) := by
  have hp := expansion_one hM
  have hu := fraction_lt hM
  have hs : 8*expansion M ≤ Real.exp ((stride M:ℝ) - fraction M) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold stride
    push_cast
    linarith [Nat.le_ceil (8*expansion M)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ 8*expansion M) hs k)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_mul]
  congr 1
  ring

private theorem CanSplit.stretched (h : CanSplit family M) (hM : 1 ≤ M) (k : ℕ)
    (hA : ‖A‖ ≤ 1) (ha : Supported (region p r) A) (hP : P ∈ family)
    (hd : k*(2*(stride M*k)+6) ≤ d)
    (hb : Outside (region p (r+d)) B) (ht : Test L B)
    (hc : Outside (region p (r+d)) C) (ht' : Test L C) :
    |probe P A B - probe P A C| ≤ (2+L)*Real.exp (-(k:ℝ)*fraction M) := by
  have hs := region_mono p (Nat.add_le_add_left hd r)
  have high : 1-fraction M ≤ Real.exp (-fraction M) := by
    linarith [Real.add_one_le_exp (-fraction M)]
  have hk := pow_le_pow_left₀ (sub_nonneg.mpr (fraction_lt hM).le) high k
  rw [← Real.exp_nat_mul, mul_neg, ← neg_mul] at hk
  refine (h.diameter hM k (stride M*k) hA ha hP (hb.mono hs) ht (hc.mono hs) ht').trans ?_
  rw [add_mul, mul_assoc L]
  exact add_le_add (mul_le_mul_of_nonneg_left hk (by norm_num))
    (mul_le_mul_of_nonneg_left (choice_bound hM k) ((norm_nonneg _).trans ht.norm))

/-- The constant is independent of the family of Gibbs amplitudes and
of the location and size of the central observable. -/
theorem diameter_constant (hM : 1 ≤ M) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Λ : Finset ℤ} {family : Set (Op Λ)} {P A B C : Op Λ}
      {p : ℤ} {r d : ℕ} {L : ℝ}, CanSplit family M → ‖A‖ ≤ 1 →
      Supported (region p r) A → P ∈ family →
      Outside (region p (r+d)) B → Test L B →
      Outside (region p (r+d)) C → Test L C →
      |probe P A B - probe P A C| ≤ (2+L)*D / ((d:ℝ)+1)^j := by
  obtain ⟨R,hR,hr⟩ := power_exp (fraction_pos hM) (2*j)
  refine ⟨(2*(stride M:ℝ)+6)^j * R,by positivity,?_⟩
  intro Λ family P A B C p r d L h hA ha hP hb ht hc ht'
  obtain ⟨k,hd,hu⟩ := choose_depth M d
  have hl := (norm_nonneg _).trans ht.norm
  refine (h.stretched hM k hA ha hP hd hb ht hc ht').trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu j)
    (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul]
  have he := mul_le_mul_of_nonneg_left (hr k)
    (by positivity : 0 ≤ (2+L) * (2*(stride M:ℝ)+6)^j)
  linarith

end Mbl.Heisenberg.Thermal
