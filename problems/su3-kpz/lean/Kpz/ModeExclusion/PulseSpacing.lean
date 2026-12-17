import Kpz.ModeExclusion.PulseCoarse

/-!
# Choosing integer spacings for a requested smoothing length

The grid is defined for every sufficiently fine lattice. Rounding both
the stride and the number of samples loses at most a factor of four
in the effective averaging length.
-/
noncomputable section
open Real Filter Topology

namespace Kpz.ModeExclusion.Quantum

variable {s N u : ℝ} {P : ℕ}

lemma floor_choice (hu : 1 ≤ u) :
    1 ≤ ⌊u⌋₊ ∧ (⌊u⌋₊:ℝ) ≤ u ∧ u ≤ 2*(⌊u⌋₊:ℝ) := by
  have hv : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
  have hr : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hv
  exact ⟨hv,Nat.floor_le (by linarith),by linarith [Nat.lt_floor_add_one u]⟩

lemma grid_exists (hs : 4 < s) (hn : s^P ≤ N)
    (hu : 1 ≤ u) (hu' : u ≤ (s^P)^2) :
    ∃ N₀ : ℝ, ∃ m j : ℕ, GridScale P s N N₀ m j ∧
      ((m*j:ℕ):ℝ) ≤ N^2/u ∧ N^2/((m*j:ℕ):ℝ) ≤ 4*u := by
  have hu₁ : 0 < u := by linarith
  have hs₁ : 0 < s^P := by positivity
  have hn₁ := hs₁.trans_le hn
  let m := ⌊(s^P)^2/u⌋₊
  let j := ⌊N^2/(s^P)^2⌋₊
  let N₀ := N / √j
  obtain ⟨hm,hm₁,hm₂⟩ := floor_choice ((one_le_div hu₁).mpr hu')
  obtain ⟨hj,hj₁,hj₂⟩ := floor_choice
    ((one_le_div (by positivity : 0 < (s^P)^2)).mpr (pow_le_pow_left₀ hs₁.le hn 2))
  have hj₃ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have nj : 0 < (j:ℝ) := by linarith
  have nm : 0 < (m:ℝ) := by exact_mod_cast hm
  have h0 : 0 < N₀ := by unfold N₀; positivity
  have hsq : N^2 = j*N₀^2 := by
    rw [show N₀=N/√j from rfl,div_pow,sq_sqrt nj.le,mul_div_cancel₀ _ nj.ne']
  have he : s^P ≤ N₀ := by
    rw [←pow_le_pow_iff_left₀ hs₁.le h0.le (by decide : (2:ℕ) ≠ 0)]
    apply le_of_mul_le_mul_left _ nj
    exact ((le_div_iff₀ (by positivity)).mp hj₁).trans_eq hsq
  have h₁ : N₀ ≤ 2*s^P := by
    rw [←pow_le_pow_iff_left₀ h0.le (by positivity) (by decide : (2:ℕ) ≠ 0)]
    apply le_of_mul_le_mul_left _ nj
    rw [←hsq]
    exact ((div_le_iff₀ (by positivity)).mp hj₂).trans
      (by change 2*(j:ℝ)*(s^P)^2 ≤ _; linarith only [mul_pos nj (sq_pos_of_pos hs₁)])
  have hc : (m:ℝ) ≤ N₀^2 := hm₁.trans
    ((div_le_self (sq_nonneg _) hu).trans (pow_le_pow_left₀ hs₁.le he 2))
  have h₂ : N₀ ≤ N := by
    rw [←pow_le_pow_iff_left₀ h0.le hn₁.le (by decide : (2:ℕ) ≠ 0),hsq]
    exact le_mul_of_one_le_left (sq_nonneg _) hj₃
  refine ⟨N₀,m,j,⟨hs,he,h₁,hc,hm,hj,hsq,h₂⟩,?_,?_⟩
  · rw [Nat.cast_mul,hsq,mul_comm (m:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hm₁.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs₁.le he 2) hu₁.le)) nj.le
  rw [Nat.cast_mul,div_le_iff₀ (by positivity)]
  exact ((div_le_iff₀ (by positivity)).mp hj₂).trans (by
    change 2*(j:ℝ)*(s^P)^2 ≤ _
    have ha : (s^P)^2 ≤ 2*(m:ℝ)*u := (div_le_iff₀ hu₁).mp hm₂
    linarith only [mul_le_mul_of_nonneg_left ha nj.le])

end Kpz.ModeExclusion.Quantum
