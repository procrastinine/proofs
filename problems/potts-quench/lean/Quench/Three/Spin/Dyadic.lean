module

public import Quench.Three.Spin.Dilation

/-!
# A dyadic comparison principle

A positive sequence that increases at every sufficiently large
doubling and is locally bounded by its values at larger arguments
is bounded by those values with a single constant on every scale.
The same argument applies to its reciprocal when the doubling
inequality goes the other way.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Potter

open Filter Topology Real SpinTorus FK Spectral RowSpectrum Quench.Potts.Three.Modular

local notation "γ₀" => (26/25:ℝ)
local notation "η₀" => (4/15:ℝ)

variable {f : Colour → ℝ} {p r c C : ℝ} {n m : ℕ}

def Comparable (G : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m, n ≤ m → G n ≤ C * G m

def LocalRatio (G : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m, n ≤ m → m ≤ 2*n → G n ≤ C * G m

variable {G : ℕ → ℝ}

theorem LocalRatio.increasing (h : LocalRatio G) (hd : ∀ᶠ n : ℕ in atTop, G n < G (2*n)) :
    Comparable G := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨l,hl⟩ := eventually_atTop.mp (h.and hd)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop l] with n hn
  intro m hm
  obtain ⟨j,hj,he⟩ := Finset.exists_max_image (Finset.Icc n m) G ⟨n,mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  obtain ⟨h₃,h₄⟩ := hl j (hn.trans h₁)
  have h₅ : m ≤ 2*j := by
    by_contra! hx
    exact h₄.not_ge (he (2*j) (mem_Icc.mpr ⟨by omega,hx.le⟩))
  exact (he n (mem_Icc.mpr ⟨le_rfl,hm⟩)).trans (h₃ m h₂ h₅)

theorem LocalRatio.decreasing (h : LocalRatio G) (hp : ∀ᶠ n : ℕ in atTop, 0 < G n)
    (hd : ∀ᶠ n : ℕ in atTop, G (2*n) < G n) : Comparable fun n => (G n)⁻¹ := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨l,hl⟩ := eventually_atTop.mp (h.and hp)
  refine LocalRatio.increasing ⟨C,hC,?_⟩ ?_
  · filter_upwards [eventually_ge_atTop l,hd] with n hn hn'
    intro m hm hm'
    have he := (hl m (hn.trans hm)).1 (2*n) hm' (by omega)
    have hx := he.trans (mul_le_mul_of_nonneg_left hn'.le hC.le)
    simp only [← one_div,← mul_div_assoc,mul_one]
    exact (div_le_div_iff₀ (hl _ hn).2 (hl m (hn.trans hm)).2).mpr (by simpa using hx)
  filter_upwards [eventually_ge_atTop l,hd] with n hn hn'
  simpa using one_div_lt_one_div_of_lt (hl (2*n) (by omega)).2 hn'

theorem Comparable.extend (h : Comparable G) (hp : ∀ n, 0 < n → 0 < G n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m, 0 < n → n ≤ m → G n ≤ C * G m := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨l,hl⟩ := eventually_atTop.mp h
  let L := l+1
  let s := Set.Icc 1 L
  obtain ⟨D,hD⟩ := (((Set.finite_Icc 1 L).prod (Set.finite_Icc 1 L)).image
    (fun p => G p.1 / G p.2)).bddAbove
  have h₀ : 1 ≤ L := Nat.succ_pos _
  have hb (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s) : G n ≤ D * G m :=
    (div_le_iff₀ (hp m hm.1)).mp (hD ⟨(n,m),⟨hn,hm⟩,rfl⟩)
  have h₁ : 1 ≤ D := by
    have hh := hb 1 1 ⟨le_rfl,h₀⟩ ⟨le_rfl,h₀⟩
    exact (le_of_mul_le_mul_right (by simpa using hh) (hp 1 Nat.one_pos))
  refine ⟨D * max 1 C,by have := one_pos.trans_le h₁;positivity,?_⟩
  intro n m hn hm
  have hm' := hp m (hn.trans_le hm)
  rw [mul_assoc]
  by_cases he : l ≤ n
  · exact (hl n he m hm).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hm'.le).trans
        (le_mul_of_one_le_left (by positivity) h₁))
  have hn' : n ∈ s := ⟨hn,by unfold L;omega⟩
  have hD' := one_pos.trans_le h₁
  rcases le_total m L with ht|ht
  · exact (hb n m hn' ⟨hn.trans_le hm,ht⟩).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm'.le (le_max_left _ _)) hD'.le)
  exact (hb n L hn' ⟨h₀,le_rfl⟩).trans
    (mul_le_mul_of_nonneg_left ((hl L (Nat.le_succ _) m ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hm'.le)) hD'.le)

end Quench.Potts.Three.Magnetic.Potter
