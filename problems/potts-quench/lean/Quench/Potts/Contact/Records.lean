module

public import Quench.Potts.Contact.Advance
public import Quench.Potts.Contact.Stretch

/-!
# The largest weighted spin mean occurs at a comparable size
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

theorem Advances.jump (h : Advances f c₀) (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hr : ρ < r) :
    ∃ B : ℕ, 1 < B ∧ ∀ᶠ n in atTop, c₀ * ceiling f γ₀ n ≤ meanSpin normalization f n →
      ceiling f γ₀ n * (n:ℝ)^r < ceiling f γ₀ (B*n) * ((B*n:ℕ):ℝ)^r := by
  obtain ⟨c,hc,h⟩ := h
  have hu := ((tendsto_rpow_atTop (sub_pos.mpr hr)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  obtain ⟨B,hB,h₁⟩ := ((eventually_gt_atTop 1).and (hu.eventually (eventually_gt_atTop 1))).exists
  have h₂ : 0 < B := by omega
  change 1 < c * (B:ℝ)^(r-ρ) at h₁
  refine ⟨B,hB,?_⟩
  filter_upwards [h B h₂,eventually_gt_atTop 0] with n hn hn'
  intro hA
  have hx := ceiling_pos hf hv γ₀ hn'
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (hn hA) (by positivity))
  refine lt_of_lt_of_eq (lt_mul_of_one_lt_left (by positivity) h₁) ?_
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),sub_eq_add_neg,
    Real.rpow_add (by positivity)]
  ring

theorem near_max (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (B : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ n : ℕ, B < n ∧ n ≤ m ∧
      ceiling f γ₀ n = meanSpin normalization f n ∧
      ceiling f γ₀ n * (n:ℝ)^γ₀ = ceiling f γ₀ m * (m:ℝ)^γ₀ := by
  let g := Sparse.scale (meanSpin normalization f) γ₀
  obtain ⟨j,hj⟩ := unbounded hf hv (show 1 < γ₀ by norm_num)
    ((range (B+1)).sup' (by simp) g)
  filter_upwards [eventually_ge_atTop j,eventually_gt_atTop 0] with m hm hm'
  obtain ⟨n,hn,he⟩ := Finset.exists_mem_eq_sup' (s := range (m+1)) (by simp) g
  have h₁ : n ≤ m := Nat.le_of_lt_succ (mem_range.mp hn)
  have h₂ : B < n := by
    by_contra! he'
    have hj' : (range (B+1)).sup' (by simp) g < g n :=
      hj.trans_le ((le_sup' g (mem_range.mpr (by omega : j < m+1))).trans_eq he)
    exact hj'.not_ge (le_sup' g (mem_range.mpr (by omega)))
  have hn' : 0 < n := by omega
  have h₃ : Sparse.Usable (meanSpin normalization f) γ₀ 1 n := by
    intro i hi
    rw [one_mul]
    exact (le_sup' g (mem_range.mpr (by omega : i < m+1))).trans_eq he
  have h₄ := ceiling_record hn' h₃
  refine ⟨n,h₂,h₁,h₄,?_⟩
  rw [h₄,mul_comm,ceiling_mul f γ₀ hm']
  exact he.symm

theorem close_record (h : Advances f 1) (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ B : ℕ, 1 < B ∧ ∀ᶠ m in atTop, ∃ n : ℕ, 2 ≤ n ∧ n ≤ m ∧ m ≤ B*n ∧
      ceiling f γ₀ n = meanSpin normalization f n := by
  obtain ⟨B,hB,h⟩ := h.jump hf hv (show ρ < γ₀ by norm_num)
  obtain ⟨l,hl⟩ := eventually_atTop.1 h
  refine ⟨B,hB,?_⟩
  filter_upwards [near_max hf hv (l+1)] with m hm
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := hm
  refine ⟨n,by omega,h₁,?_,h₂⟩
  by_contra! hs
  have h₄ := hl n (by omega) (by rw [one_mul,h₂])
  exact h₄.not_ge ((ceiling_mono f _ (Nat.mul_pos (by omega) (by omega)) hs.le).trans_eq h₃.symm)

theorem comparable_large (h : Advances f 1) (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ceiling f γ₀ m ≤ C * meanSpin normalization f m := by
  obtain ⟨B,_,h⟩ := close_record h hf hv
  obtain ⟨c,hc,h₁⟩ := stretch hf B
  obtain ⟨C,hC,h₂⟩ := larger (b := B) f (show 0 ≤ γ₀ by norm_num)
  refine ⟨C/c,by positivity,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨n,hn,hle,hB,he⟩ := hm
  refine (h₂ n m (by omega) hle (by exact_mod_cast hB)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (h₁ n m hn hle hB he) hC.le


theorem comparable (h : Advances f 1) (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ceiling f γ₀ m ≤ C * meanSpin normalization f m := by
  obtain ⟨C,hC,h⟩ := comparable_large h hf hv
  obtain ⟨l,hl⟩ := eventually_atTop.1 h
  let g := fun i => ceiling f γ₀ i / meanSpin normalization f i
  let B := (range (l+1)).sup' (by simp) g
  refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
  intro m hm
  have hp := mean_pos hf hv hm
  apply (div_le_iff₀ hp).mp
  rcases le_total l m with hle|hle
  · exact ((div_le_iff₀ hp).mpr (hl m hle)).trans (le_max_left _ _)
  exact (show g m ≤ B from le_sup' g (mem_range.mpr (by omega))).trans (le_max_right _ _)

theorem small_seed (h : Advances f 1) (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℕ, 0 < m → c₀ * ceiling f γ₀ m ≤ meanSpin normalization f m := by
  obtain ⟨C,hC,h⟩ := comparable h hf hv
  exact ⟨C⁻¹,by positivity,fun m hm => (inv_mul_le_iff₀ hC).mpr (h m hm)⟩
end Quench.Potts.Contact
end
