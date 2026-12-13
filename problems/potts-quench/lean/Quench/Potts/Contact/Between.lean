module

public import Quench.Potts.Contact.Records

/-!
# Uniform comparison between every two circumferences
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

open SpinTorus Three Three.Magnetic FK
open scoped Classical

variable {n m j : ℕ} {α γ δ K U c c₀ p q σ : ℝ} {N : ℕ → ℕ} {f : Colour → ℝ}

local notation "η" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ρ" => (29/30:ℝ)
local notation "κ" => (58/75:ℝ)
local notation "k" => (4/3:ℝ)

variable {B : ℕ}

theorem bounded_ratio (hr : 0 < r) (hB : (m:ℝ) ≤ B*n)
    (hn : 0 < n) (hm : n ≤ m) :
    ceiling f γ₀ n * (n:ℝ)^r ≤ (B:ℝ)^γ₀ * (ceiling f γ₀ m * (m:ℝ)^r) := by
  have hm' := hn.trans_le hm
  have hp : 0 ≤ ceiling f γ₀ m :=
    (meanSpin_nonneg calibrated _ _).trans (mean_le_ceiling _ _ hm')
  rw [← mul_assoc]
  refine mul_le_mul ((ceiling_compare f γ₀ hn hm).trans ?_) ?_ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr hB) (by norm_num)) hp
  exact rpow_le_rpow (by positivity) (by exact_mod_cast hm) hr.le

theorem jumping (h : ∀ c₀, 0 < c₀ → Advances f c₀) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hr : ρ < r) :
    ∃ B : ℕ, 1 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m →
      ceiling f γ₀ n * (n:ℝ)^r ≤ (B:ℝ)^γ₀ * (ceiling f γ₀ m * (m:ℝ)^r) := by
  obtain ⟨c₀,hc,h₀⟩ := small_seed (h 1 one_pos) hf hv
  obtain ⟨B,hB,h⟩ := (h c₀ hc).jump hf hv hr
  obtain ⟨l,hl⟩ := eventually_atTop.1 h
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop l,eventually_gt_atTop 0] with n hn hn'
  intro m hm
  let g := fun i => ceiling f γ₀ i * (i:ℝ)^r
  obtain ⟨j,hj,he⟩ := Finset.exists_max_image (Finset.Icc n m) g
    ⟨n,mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hp := hn'.trans_le h₁
  have h₃ : m < B*j := by
    by_contra! hx
    exact (hl j (hn.trans h₁) (h₀ j hp)).not_ge
      (he (B*j) (mem_Icc.mpr ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by omega)),hx⟩))
  refine (he n (mem_Icc.mpr ⟨le_rfl,hm⟩)).trans ?_
  exact bounded_ratio (B := B) (by linarith) (by exact_mod_cast h₃.le) hp h₂

theorem across (h : ∀ c₀, 0 < c₀ → Advances f c₀) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hr : ρ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n → n ≤ m →
      ceiling f γ₀ n * (n:ℝ)^r ≤ C * (ceiling f γ₀ m * (m:ℝ)^r) := by
  obtain ⟨B,hB,h⟩ := jumping h hf hv hr
  obtain ⟨l,hl⟩ := eventually_atTop.1 h
  let L := l+1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hp : 1 ≤ (B:ℝ)^γ₀ := Real.one_le_rpow (by exact_mod_cast hB.le) (by norm_num)
  have hq : 1 ≤ (L:ℝ)^γ₀ := Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
  refine ⟨(L:ℝ)^γ₀*(B:ℝ)^γ₀,one_pos.trans_le (one_le_mul_of_one_le_of_one_le hq hp),?_⟩
  intro n m hn hm
  have hw := ceiling_pos hf hv γ₀ (hn.trans_le hm)
  rw [mul_assoc]
  by_cases hg : l ≤ n
  · exact (hl n hg m hm).trans (le_mul_of_one_le_left (by positivity) hq)
  let j := min L m
  have hj : n ≤ j := le_min (by unfold L; omega) hm
  have hs : j ≤ L*n := (min_le_left L m).trans (Nat.le_mul_of_pos_right _ hn)
  refine (bounded_ratio (B := L) (by linarith) (by exact_mod_cast hs) hn hj).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total L m with hu|hu
  · unfold j
    rw [min_eq_left hu]
    exact hl L (Nat.le_succ l) m hu
  unfold j
  rw [min_eq_right hu]
  exact le_mul_of_one_le_left (by positivity) hp

theorem exponent (h : ∀ c₀, 0 < c₀ → Advances f c₀) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hr : ρ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n → n ≤ m →
      meanSpin normalization f n ≤ C*((m:ℝ)/n)^r*meanSpin normalization f m := by
  obtain ⟨C,hC,h₁⟩ := across h hf hv hr
  obtain ⟨D,hD,h₂⟩ := comparable (h 1 one_pos) hf hv
  refine ⟨C*D,by positivity,fun n m hn hm => ?_⟩
  apply (Sparse.usable_iff hn).mp
  rw [Sparse.scale,Sparse.scale,mul_comm _ (meanSpin _ _ n)]
  refine ((mul_le_mul_of_nonneg_right (mean_le_ceiling f γ₀ hn) (by positivity)).trans
    (h₁ n m hn hm)).trans ?_
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h₂ m (hn.trans_le hm)) (rpow_nonneg (Nat.cast_nonneg m) r)) hC.le
  exact he.trans_eq (by ring)


theorem lower (h : ∀ c₀, 0 < c₀ → Advances f c₀) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hr : ρ < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → c / (m:ℝ)^r ≤ meanSpin normalization f m := by
  obtain ⟨C,hC,h⟩ := exponent h hf hv hr
  have h₁ := mean_pos hf hv (show 0 < (1:ℕ) by norm_num)
  refine ⟨meanSpin normalization f 1/C,by positivity,fun m hm => ?_⟩
  have h₂ := h 1 m Nat.one_pos hm
  rw [Nat.cast_one,div_one] at h₂
  rw [div_le_iff₀ (by positivity),div_le_iff₀ hC]
  exact h₂.trans_eq (by ring)
end Quench.Potts.Contact
end
