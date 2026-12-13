import Kpz.Profile.ScatterJointHighest

/-!
# The two possible pairs of highest weights

In a tensor square of equal rectangles, subtract the common scalar
shift from its ordinary weights. Each highest vector then has
weights at least the original height on the first occupied colours.
The total weight rules out every pair of neighbouring radii except
the horizontal and vertical pairs.
-/

noncomputable section

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {d n a s p q : ℕ}

def weightMass (d n a : ℕ) : ℝ := a * ((n:ℝ) + d - a)

lemma centeredWeight_sum (ha : a ≤ d) (n : ℕ) :
    (∑ i : Fin d, centeredWeight n a i) =
      (weightMass d n a : ℂ) - (d:ℂ) * n / 2 := by
  have he (i : Fin d) : centeredWeight n a i =
      (a:ℂ) - n/2 + (if i.val < a then (n:ℂ) - a else 0) := by
    rw [centeredWeight]
    split_ifs <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, occupied_count ha,
    card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, weightMass]
  push_cast
  ring

lemma centeredWeight_upper (ha : a ≤ n) (i : Fin d) :
    (centeredWeight n a i).re ≤ (n:ℝ)/2 := by
  rw [centeredWeight]
  split_ifs
  · simp
  have he : (a:ℝ) ≤ n := by exact_mod_cast ha
  simp only [Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re]
  linarith

lemma weightMass_strict {x y : ℕ} (hy : y ≤ d) (hn : y ≤ n) (h : x < y) :
    weightMass d n x < weightMass d n y := by
  have h₁ : (x:ℝ) < y := by exact_mod_cast h
  have h₂ : (y:ℝ) ≤ d := by exact_mod_cast hy
  have h₃ : (y:ℝ) ≤ n := by exact_mod_cast hn
  rw [weightMass, weightMass]
  nlinarith [mul_pos (sub_pos.mpr h₁)
    (show 0 < (n:ℝ) + d - y - x by linarith)]

lemma weightMass_mono {x y : ℕ} (hy : y ≤ d) (hn : y ≤ n) (h : x ≤ y) :
    weightMass d n x ≤ weightMass d n y := by
  rcases h.eq_or_lt with he | he
  · rw [he]
  exact (weightMass_strict hy hn he).le

lemma occupied_constraints (hn : 1 ≤ n) (ha : a ≤ d) (hp : p ≤ n+1) (hq : q ≤ n-1)
    (hb : ∀ i : Fin d, i.val < a →
      (a:ℝ) ≤ (centeredWeight (n+1) p i + centeredWeight (n-1) q i).re) :
    a ≤ p ∧ a-1 ≤ q := by
  constructor
  · by_contra! h
    let i : Fin d := ⟨p, by omega⟩
    have he := hb i h
    rw [Complex.add_re, centeredWeight, ite_eq_right (lt_irrefl p), Complex.sub_re,
      Complex.natCast_re, Complex.div_ofNat_re, Complex.natCast_re] at he
    have hl : (p:ℝ) < a := by exact_mod_cast h
    have hu := centeredWeight_upper hq i
    rw [Nat.cast_sub hn, Nat.cast_one] at hu
    push_cast at he
    linarith
  by_contra! h
  let i : Fin d := ⟨q, by omega⟩
  have he := hb i (by show q < a; omega)
  conv_rhs at he =>
    rw [Complex.add_re]
    rhs
    rw [centeredWeight, ite_eq_right (lt_irrefl q), Complex.sub_re,
      Complex.natCast_re, Complex.div_ofNat_re, Complex.natCast_re, Nat.cast_sub hn,
      Nat.cast_one]
  have hl : (q:ℝ) + 1 < a := by exact_mod_cast (show q+1 < a by omega)
  have hu := centeredWeight_upper hp i
  push_cast at hu
  linarith

theorem adjacent_heights (hn : a+1 ≤ n) (ha₀ : 1 ≤ a) (ha : a < d)
    (hp : p ≤ d) (hq : q ≤ d) (hp' : p ≤ n+1) (hq' : q ≤ n-1)
    (hb : ∀ i : Fin d, i.val < a →
      (a:ℝ) ≤ (centeredWeight (n+1) p i + centeredWeight (n-1) q i).re)
    (hm : weightMass d (n+1) p + weightMass d (n-1) q = 2 * weightMass d n a) :
    p = a ∧ q = a ∨ p = a+1 ∧ q = a-1 := by
  have hn₀ : 1 ≤ n := by omega
  obtain ⟨h₁,h₂⟩ := occupied_constraints hn₀ ha.le hp' hq' hb
  by_cases h : a ≤ q
  · left
    have he : weightMass d (n+1) a + weightMass d (n-1) a = 2 * weightMass d n a := by
      unfold weightMass
      rw [Nat.cast_sub hn₀]
      push_cast
      ring
    constructor
    · by_contra hne
      linarith [weightMass_strict hp hp' (lt_of_le_of_ne h₁ (Ne.symm hne)),
        weightMass_mono hq hq' h]
    by_contra hne
    linarith [weightMass_strict hq hq' (lt_of_le_of_ne h (Ne.symm hne)),
      weightMass_mono hp hp' h₁]
  have hq₀ : q = a-1 := by omega
  subst q
  refine Or.inr ⟨?_, rfl⟩
  have he : weightMass d (n+1) (a+1) + weightMass d (n-1) (a-1) =
      2 * weightMass d n a := by
    unfold weightMass
    rw [Nat.cast_sub hn₀, Nat.cast_sub ha₀]
    push_cast
    ring
  rcases lt_trichotomy p (a+1) with hp₀ | hp₀ | hp₀
  · linarith [weightMass_strict (d := d) (n := n+1) ha (by omega) hp₀]
  · exact hp₀
  linarith [weightMass_strict hp hp' hp₀]

end Kpz.Profile.Scatter
