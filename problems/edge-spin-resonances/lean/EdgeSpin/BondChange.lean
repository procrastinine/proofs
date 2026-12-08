import EdgeSpin.Defs

/-!
# The bond-change identity, bond parity, and the reduced-ratio arithmetic

* `energy_flip_sub`: `E(s^F) - E(s) = 2 J Δn₁ + 2 J₂ Δn₂`, where
  `Δn_d = bondChange L d F s = ∑_{cut bonds (i,i+d)} s_i s_{i+d}`.
* `bondChange_one_odd`: if `1 ∈ F` and `L ∉ F` then `Δn₁` is odd.
* `abs_bondChange_le`: `|Δn_d| ≤ C_d` (number of cut bonds of range `d`).
* `ratio_arith`: `q Δn₁ + p Δn₂ = 0`, `Δn₁` odd, `gcd(|p|,q) = 1` force
  `p` odd, `q ≤ |Δn₂|`, `|p| ≤ |Δn₁|`.
-/

namespace EdgeSpin

open Finset

/-- Signed change of the number of broken bonds of range `d`:
`Δn_d = ∑_{i=1}^{L-d} [exactly one of i, i+d in F] s_i s_{i+d}`. -/
def bondChange (L d : ℕ) (F : Finset ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Icc 1 (L - d), if (i ∈ F ↔ i + d ∈ F) then 0 else s i * s (i + d)

/-- Number `C_d` of cut bonds of range `d` (bonds `(i, i+d)` inside the chain with exactly one
endpoint in `F`), as an integer. -/
def cutZ (L d : ℕ) (F : Finset ℕ) : ℤ :=
  ∑ i ∈ Icc 1 (L - d), if (i ∈ F ↔ i + d ∈ F) then 0 else 1

lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ i ∈ Icc 1 n, g i = ∑ i ∈ range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

lemma flip_mul (F : Finset ℕ) (s : ℕ → ℤ) (i d : ℕ) :
    flipAt F s i * flipAt F s (i + d) =
      s i * s (i + d) - 2 * (if (i ∈ F ↔ i + d ∈ F) then 0 else s i * s (i + d)) := by
  unfold flipAt
  by_cases h1 : i ∈ F <;> by_cases h2 : i + d ∈ F <;> simp [h1, h2] <;> ring

lemma sum_flip (F : Finset ℕ) (s : ℕ → ℤ) (S : Finset ℕ) (d : ℕ) :
    ∑ i ∈ S, (flipAt F s i : ℝ) * (flipAt F s (i + d) : ℝ) =
      ∑ i ∈ S, (s i : ℝ) * (s (i + d) : ℝ) -
        2 * ((∑ i ∈ S, if (i ∈ F ↔ i + d ∈ F) then 0 else s i * s (i + d) : ℤ) : ℝ) := by
  have h : ∀ i ∈ S, (flipAt F s i : ℝ) * (flipAt F s (i + d) : ℝ) =
      (s i : ℝ) * (s (i + d) : ℝ) -
        2 * (((if (i ∈ F ↔ i + d ∈ F) then 0 else s i * s (i + d) : ℤ)) : ℝ) := by
    intro i _
    have := congrArg (fun z : ℤ => (z : ℝ)) (flip_mul F s i d)
    push_cast at this ⊢
    linarith
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  rfl

/-- Bond-change identity: `E(s^F) - E(s) = 2 J Δn₁ + 2 J₂ Δn₂`. -/
theorem energy_flip_sub (J J₂ : ℝ) (L : ℕ) (F : Finset ℕ) (s : ℕ → ℤ) :
    energy J J₂ L (flipAt F s) - energy J J₂ L s =
      2 * J * (bondChange L 1 F s : ℝ) + 2 * J₂ * (bondChange L 2 F s : ℝ) := by
  unfold energy bondChange
  rw [sum_flip F s _ 1, sum_flip F s _ 2]
  ring

lemma spin_mul_spin {L : ℕ} {s : ℕ → ℤ} (hs : IsSpinConfig L s) {d i : ℕ}
    (hi : i ∈ Icc 1 (L - d)) : s i * s (i + d) = 1 ∨ s i * s (i + d) = -1 := by
  rw [Finset.mem_Icc] at hi
  have h1 := hs i (by rw [Finset.mem_Icc]; omega)
  have h2 := hs (i + d) (by rw [Finset.mem_Icc]; omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- `|Δn_d| ≤ C_d`. -/
theorem abs_bondChange_le {L : ℕ} {s : ℕ → ℤ} (hs : IsSpinConfig L s) (d : ℕ)
    (F : Finset ℕ) : |bondChange L d F s| ≤ cutZ L d F := by
  unfold bondChange cutZ
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  split_ifs
  · simp
  · rcases spin_mul_spin hs (d := d) hi with h | h <;> simp [h]

/-- `Δn_d ≡ C_d (mod 2)`. -/
lemma two_dvd_bondChange_sub {L : ℕ} {s : ℕ → ℤ} (hs : IsSpinConfig L s) (d : ℕ)
    (F : Finset ℕ) : (2 : ℤ) ∣ bondChange L d F s - cutZ L d F := by
  unfold bondChange cutZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  split_ifs
  · simp
  · rcases spin_mul_spin hs (d := d) hi with h | h <;> simp [h]

/-- Telescoping parity of the nearest-neighbour cut count. -/
lemma cut_parity_aux (F : Finset ℕ) (m : ℕ) :
    (2 : ℤ) ∣ (∑ i ∈ range m, (if (i + 1 ∈ F ↔ i + 1 + 1 ∈ F) then (0 : ℤ) else 1)) +
      (if 1 ∈ F then 1 else 0) + (if m + 1 ∈ F then 1 else 0) := by
  induction m with
  | zero =>
    by_cases h : 1 ∈ F <;> simp [h]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ i ∈ range m, (if (i + 1 ∈ F ↔ i + 1 + 1 ∈ F) then (0 : ℤ) else 1)
    by_cases h1 : m + 1 ∈ F <;> by_cases h2 : m + 1 + 1 ∈ F <;> by_cases h0 : 1 ∈ F <;>
      simp [h1, h2, h0] at ih ⊢ <;> omega

/-- If `1 ∈ F`, `L ∉ F` and `L ≥ 1`, the number of nearest-neighbour cuts is odd. -/
lemma cutZ_one_odd {L : ℕ} {F : Finset ℕ} (hL1 : 1 ≤ L) (h1 : 1 ∈ F) (hL : L ∉ F) :
    Odd (cutZ L 1 F) := by
  have h := cut_parity_aux F (L - 1)
  have hL' : L - 1 + 1 = L := by omega
  rw [hL'] at h
  simp only [h1, hL, ite_true, ite_false] at h
  unfold cutZ
  rw [sum_Icc_one_eq_sum_range]
  obtain ⟨k, hk⟩ := h
  exact ⟨k - 1, by linarith⟩

/-- If `1 ∈ F`, `L ∉ F` and `L ≥ 1`, then `Δn₁` is odd. -/
theorem bondChange_one_odd {L : ℕ} {s : ℕ → ℤ} (hs : IsSpinConfig L s) {F : Finset ℕ}
    (hL1 : 1 ≤ L) (h1 : 1 ∈ F) (hL : L ∉ F) : Odd (bondChange L 1 F s) := by
  obtain ⟨k, hk⟩ := two_dvd_bondChange_sub hs 1 F
  obtain ⟨j, hj⟩ := cutZ_one_odd hL1 h1 hL
  exact ⟨k + j, by linarith⟩

/-- Arithmetic of an equal-energy pair at the reduced ratio `J₂/J = p/q`. -/
theorem ratio_arith (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Nat.gcd p.natAbs q = 1)
    (X₁ X₂ : ℤ) (h : (q : ℤ) * X₁ + p * X₂ = 0) (hodd : Odd X₁) :
    Odd p ∧ (q : ℤ) ≤ |X₂| ∧ |p| ≤ |X₁| := by
  have hg : Int.gcd (q : ℤ) p = 1 := by
    rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
    exact hpq
  have hdvd : (q : ℤ) ∣ p * X₂ := ⟨-X₁, by linarith⟩
  obtain ⟨m, hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hg
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hX1 : X₁ = -(p * m) := by
    have h' : (q : ℤ) * (X₁ + p * m) = 0 := by rw [hm] at h; linear_combination h
    have := (mul_eq_zero.mp h').resolve_left hq0
    linarith
  have hpm : Odd (p * m) := by
    have := hodd.neg
    rwa [hX1, neg_neg] at this
  have hp : Odd p := Int.Odd.of_mul_left hpm
  have hm1 : 1 ≤ |m| := Int.one_le_abs (fun h0 => by
    rw [h0, mul_zero] at hpm
    exact (Int.not_odd_zero hpm))
  refine ⟨hp, ?_, ?_⟩
  · rw [hm, abs_mul, abs_of_pos (by exact_mod_cast hq : (0 : ℤ) < q)]
    nlinarith
  · rw [hX1, abs_neg, abs_mul]
    nlinarith [abs_nonneg p]

end EdgeSpin
