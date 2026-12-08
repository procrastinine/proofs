import EdgeSpin.CutBound

/-!
# (A1) selection rule and lower bound; (A3) irrational ratios and `J₂ = 0`

The core statements `*_of_last_not_flipped` assume only `1 ∈ F` and `L ∉ F`; the
two-site buffer of `IsLocalLeftEdgeReversal` implies `L ∉ F`.
-/

namespace EdgeSpin

open Finset

lemma one_le_of_one_mem {L : ℕ} {α : ℕ → ℕ} (h1 : 1 ∈ netFlips L α) : 1 ≤ L := by
  have := (mem_netFlips.mp h1).1
  rw [Finset.mem_Icc] at this
  omega

lemma last_not_mem {L : ℕ} {α : ℕ → ℕ} (hloc : IsLocalLeftEdgeReversal L α) :
    L ∉ netFlips L α := fun h => by have := hloc.2 L h; omega

/-- Equal energy means `J Δn₁ + J₂ Δn₂ = 0`. -/
lemma lin_of_eq {J J₂ : ℝ} {L : ℕ} {F : Finset ℕ} {s : ℕ → ℤ}
    (heq : energy J J₂ L (flipAt F s) = energy J J₂ L s) :
    J * (bondChange L 1 F s : ℝ) + J₂ * (bondChange L 2 F s : ℝ) = 0 := by
  have := energy_flip_sub J J₂ L F s
  rw [heq, sub_self] at this
  linarith

/-- (A1), core form: only `1 ∈ F` and `L ∉ F` are assumed about the right end. -/
theorem selection_and_lower_bound_of_last_not_flipped
    (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Nat.gcd p.natAbs q = 1)
    (hratio : J₂ / J = p / q)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (α : ℕ → ℕ)
    (hconn : IsConnected L α) (h1 : 1 ∈ netFlips L α) (hL : L ∉ netFlips L α)
    (heq : energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s) :
    Odd p ∧ K p q ≤ degree L α := by
  set F := netFlips L α with hF
  set X₁ := bondChange L 1 F s with hX₁
  set X₂ := bondChange L 2 F s with hX₂
  have hodd : Odd X₁ := bondChange_one_odd hs (one_le_of_one_mem h1) h1 hL
  have hlin := lin_of_eq heq
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hJ2 : J₂ * q = J * p := by
    field_simp at hratio
    linarith
  have hR : J * ((q : ℝ) * X₁ + p * X₂) = 0 := by
    have e : J * ((q : ℝ) * X₁ + p * X₂) =
        q * (J * X₁ + J₂ * X₂) + (J * p - J₂ * q) * X₂ := by ring
    rw [e, hlin, hJ2]
    ring
  have hZ : (q : ℤ) * X₁ + p * X₂ = 0 := by
    have := (mul_eq_zero.mp hR).resolve_left hJ
    exact_mod_cast this
  obtain ⟨hp, hq2, hp1⟩ := ratio_arith p q hq hpq X₁ X₂ hZ hodd
  have hc1 := abs_bondChange_le hs 1 F
  have hc2 := abs_bondChange_le hs 2 F
  obtain ⟨hb2, hb12⟩ := cut_bounds hconn h1
  refine ⟨hp, ?_⟩
  have hpa : (p.natAbs : ℤ) = |p| := Int.natCast_natAbs p
  have hA : q ≤ degree L α := by
    have : (q : ℤ) ≤ degree L α := by linarith
    exact_mod_cast this
  have hB : p.natAbs + q ≤ 2 * degree L α := by
    have : (p.natAbs : ℤ) + q ≤ 2 * degree L α := by linarith
    exact_mod_cast this
  unfold K
  apply max_le hA
  omega

/-- **(A1) Selection rule and lower bound.**  Let `J₂/J = p/q` with `q > 0`,
`gcd(|p|, q) = 1`.  If a connected local left-edge reversal `α` connects two classical
configurations `s` and `s^F` of equal energy, then `p` is odd and the degree is at least
`K = max {q, ⌈(|p|+q)/2⌉}`. -/
theorem selection_and_lower_bound
    (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Nat.gcd p.natAbs q = 1)
    (hratio : J₂ / J = p / q)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (α : ℕ → ℕ)
    (hconn : IsConnected L α) (hloc : IsLocalLeftEdgeReversal L α)
    (heq : energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s) :
    Odd p ∧ K p q ≤ degree L α :=
  selection_and_lower_bound_of_last_not_flipped J J₂ hJ p q hq hpq hratio L s hs α hconn
    hloc.1 (last_not_mem hloc) heq

/-- (A3), core form: only `1 ∈ F` and `L ∉ F` are assumed; connectivity is not needed. -/
theorem no_degeneracy_of_last_not_flipped
    (J J₂ : ℝ) (hJ : J ≠ 0) (hratio : Irrational (J₂ / J) ∨ J₂ = 0)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (F : Finset ℕ)
    (hL1 : 1 ≤ L) (h1 : 1 ∈ F) (hL : L ∉ F) :
    energy J J₂ L (flipAt F s) ≠ energy J J₂ L s := by
  intro heq
  set X₁ := bondChange L 1 F s with hX₁
  set X₂ := bondChange L 2 F s with hX₂
  have hodd : Odd X₁ := bondChange_one_odd hs hL1 h1 hL
  have hX1 : (X₁ : ℝ) ≠ 0 := by
    have : X₁ ≠ 0 := fun h => by rw [h] at hodd; exact Int.not_odd_zero hodd
    exact_mod_cast this
  have hlin := lin_of_eq heq
  rcases hratio with hirr | h0
  · by_cases hX2 : (X₂ : ℝ) = 0
    · rw [hX2, mul_zero, add_zero] at hlin
      exact hX1 ((mul_eq_zero.mp hlin).resolve_left hJ)
    · apply hirr.ne_rat ((-X₁ : ℚ) / X₂)
      push_cast
      field_simp
      linarith
  · rw [h0, zero_mul, add_zero] at hlin
    exact hX1 ((mul_eq_zero.mp hlin).resolve_left hJ)

/-- **(A3) Irrational ratio or `J₂ = 0`.**  For real `J ≠ 0`, `J₂` with `J₂/J` irrational
or `J₂ = 0`, no local left-edge reversal (connected or not) connects two classical
configurations of equal energy. -/
theorem no_degeneracy_irrational_or_zero
    (J J₂ : ℝ) (hJ : J ≠ 0) (hratio : Irrational (J₂ / J) ∨ J₂ = 0)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (α : ℕ → ℕ)
    (hloc : IsLocalLeftEdgeReversal L α) :
    energy J J₂ L (flipAt (netFlips L α) s) ≠ energy J J₂ L s :=
  no_degeneracy_of_last_not_flipped J J₂ hJ hratio L s hs (netFlips L α)
    (one_le_of_one_mem hloc.1) hloc.1 (last_not_mem hloc)

/-- Equal energy at `J₂/J = p/q` gives the integer relation `q Δn₁ + p Δn₂ = 0`. -/
lemma int_relation {J J₂ : ℝ} (hJ : J ≠ 0) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hratio : J₂ / J = p / q) {L : ℕ} {F : Finset ℕ} {s : ℕ → ℤ}
    (heq : energy J J₂ L (flipAt F s) = energy J J₂ L s) :
    (q : ℤ) * bondChange L 1 F s + p * bondChange L 2 F s = 0 := by
  have hlin := lin_of_eq heq
  have hJ2 : J₂ * q = J * p := by
    field_simp at hratio
    linarith
  have hR : J * ((q : ℝ) * bondChange L 1 F s + p * bondChange L 2 F s) = 0 := by
    have e : J * ((q : ℝ) * bondChange L 1 F s + p * bondChange L 2 F s) =
        q * (J * bondChange L 1 F s + J₂ * bondChange L 2 F s) +
          (J * p - J₂ * q) * bondChange L 2 F s := by ring
    rw [e, hlin, hJ2]
    ring
  have := (mul_eq_zero.mp hR).resolve_left hJ
  exact_mod_cast this

/-- **Parity selection (Theorem A(a) of the manuscript, rational part).**  At `J₂/J = p/q` in lowest terms,
if `s` and `s^F` have equal energy for some set of sites `F` with `1 ∈ F` and `L ∉ F`, then `p`
is odd.  No connectivity is assumed. -/
theorem parity_selection (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Nat.gcd p.natAbs q = 1) (hratio : J₂ / J = p / q)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (F : Finset ℕ) (hF : F ⊆ Icc 1 L)
    (h1 : 1 ∈ F) (hL : L ∉ F)
    (heq : energy J J₂ L (flipAt F s) = energy J J₂ L s) : Odd p := by
  have hL1 : 1 ≤ L := (Finset.mem_Icc.mp (hF h1)).2
  exact (ratio_arith p q hq hpq _ _ (int_relation hJ hq hratio heq)
    (bondChange_one_odd hs hL1 h1 hL)).1

/-- **Theorem A(a) of the manuscript.**  If `J₂/J` is irrational, or `J₂/J = p/q` in lowest terms with
`q > 0` and `p` even (this includes `J₂ = 0`, as `0/1`), then `E(s^F) ≠ E(s)` for every
configuration `s` and every set of sites `F` with `1 ∈ F` and `L ∉ F`. -/
theorem no_degeneracy_irrational_or_even (J J₂ : ℝ) (hJ : J ≠ 0)
    (hx : Irrational (J₂ / J) ∨
      ∃ (p : ℤ) (q : ℕ), 0 < q ∧ Nat.gcd p.natAbs q = 1 ∧ J₂ / J = p / q ∧ Even p)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (F : Finset ℕ) (hF : F ⊆ Icc 1 L)
    (h1 : 1 ∈ F) (hL : L ∉ F) :
    energy J J₂ L (flipAt F s) ≠ energy J J₂ L s := by
  rcases hx with hirr | ⟨p, q, hq, hpq, hratio, hev⟩
  · exact no_degeneracy_of_last_not_flipped J J₂ hJ (Or.inl hirr) L s hs F
      (Finset.mem_Icc.mp (hF h1)).2 h1 hL
  · intro heq
    exact (Int.not_even_iff_odd.mpr
      (parity_selection J J₂ hJ p q hq hpq hratio L s hs F hF h1 hL heq)) hev

end EdgeSpin
