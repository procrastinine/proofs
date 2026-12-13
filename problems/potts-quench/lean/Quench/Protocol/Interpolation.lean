module

public import Quench.Protocol.FiniteProbe
public import Mathlib.Analysis.Complex.Hadamard

/-!
# Interpolation over the exponent simplex

To bound a holomorphic function with nonnegative real exponents
of sum one, it suffices to check the vertical translates of the
vertices. Along one complex line we transfer weight between two
positive entries. At either end of the strip one entry disappears.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Complex.HadamardThreeLines

variable {α : Type*} {S : Finset α} {z : α → ℂ}

structure Exponents (S : Finset α) (z : α → ℂ) : Prop where
  nonnegative : ∀ i ∈ S, 0 ≤ (z i).re
  mass : ∑ i ∈ S, (z i).re = 1

def EntireLines (f : (α → ℂ) → ℂ) :=
  ∀ g : ℂ → α → ℂ, (∀ i, Differentiable ℂ (fun s => g s i)) →
    Differentiable ℂ (fun s => f (g s))

section
variable [DecidableEq α]

def exchange (z : α → ℂ) (i j : α) (s : ℂ) (k : α) :=
  z k + (if k = i then s else 0) - (if k = j then s else 0)

def passage (z : α → ℂ) (i j : α) (s : ℂ) :=
  exchange z i j ((((z i).re + (z j).re : ℝ) : ℂ)*s - (z i).re)

theorem passage_differentiable (z : α → ℂ) (i j k : α) :
    Differentiable ℂ (fun s => passage z i j s k) := by
  unfold passage exchange
  split_ifs <;> fun_prop

theorem passage_left {i j : α} (hij : i ≠ j) (s : ℂ) :
    (passage z i j s i).re = ((z i).re + (z j).re)*s.re := by
  simp [passage,exchange,hij,mul_re]

theorem passage_right {i j : α} (hij : i ≠ j) (s : ℂ) :
    (passage z i j s j).re = ((z i).re + (z j).re)*(1-s.re) := by
  simp [passage,exchange,hij.symm,mul_re]
  ring

theorem passage_other {i j k : α} (hi : k ≠ i) (hj : k ≠ j) (s : ℂ) :
    passage z i j s k = z k := by simp [passage,exchange,hi,hj]

theorem Exponents.passage {i j : α} (h : Exponents S z) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) {s : ℂ} (hs : s.re ∈ Icc (0:ℝ) 1) : Exponents S (passage z i j s) where
  nonnegative k hk := by
    have hp := add_nonneg (h.nonnegative _ hi) (h.nonnegative _ hj)
    by_cases hu : k = i
    · subst k
      rw [passage_left hij]
      exact mul_nonneg hp hs.1
    by_cases hv : k = j
    · subst k
      rw [passage_right hij]
      exact mul_nonneg hp (sub_nonneg.mpr hs.2)
    rw [passage_other hu hv]
    exact h.nonnegative _ hk
  mass := by
    unfold Quench.Protocol.passage exchange
    simp only [sub_re,add_re,Finset.sum_sub_distrib,Finset.sum_add_distrib,h.mass]
    simp [apply_ite Complex.re,hi,hj]

theorem passage_center {i j : α} (hp : 0 < (z i).re + (z j).re) :
    passage z i j ((z i).re / ((z i).re + (z j).re) : ℝ) = z := by
  have he : (((z i).re + (z j).re : ℝ) : ℂ) * ((z i).re / ((z i).re + (z j).re) : ℝ) -
      (z i).re = 0 := by
    rw [← ofReal_mul,mul_div_cancel₀ _ hp.ne',sub_self]
  ext k
  rw [passage,he]
  simp [exchange]

end

theorem simplex_interpolation (S : Finset α) (f : (α → ℂ) → ℂ)
    (hd : EntireLines f) {M : ℝ} (hb : ∀ z, Exponents S z → ‖f z‖ ≤ M)
    (hv : ∀ z, ∀ j ∈ S, (z j).re = 1 → (∀ i ∈ S, i ≠ j → (z i).re = 0) → ‖f z‖ ≤ 1)
    {z : α → ℂ} (hz : Exponents S z) : ‖f z‖ ≤ 1 := by
  classical
  suffices ∀ P : Finset α, ∀ z, Exponents S z →
      (∀ i ∈ S, 0 < (z i).re → i ∈ P) → ‖f z‖ ≤ 1 from
    this S z hz (fun _ hi _ => hi)
  intro P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro w hw hp
    obtain ⟨i,hi,hpi⟩ := (Finset.sum_pos_iff_of_nonneg hw.nonnegative).mp
      (by rw [hw.mass]; norm_num)
    by_cases hu : ∀ j ∈ S, j ≠ i → (w j).re = 0
    · exact hv w i hi ((Finset.sum_eq_single_of_mem i hi hu).symm.trans hw.mass) hu
    push Not at hu
    obtain ⟨j,hj,hji,hpj⟩ := hu
    have hj' := (hw.nonnegative j hj).lt_of_ne (Ne.symm hpj)
    have hm := add_pos hpi hj'
    let F := fun s => f (passage w i j s)
    have he : Differentiable ℂ F := hd _ (passage_differentiable w i j)
    have hr {s : ℂ} (hs : s.re ∈ Icc (0:ℝ) 1) :=
      hw.passage hi hj hji.symm hs
    have hbounded : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
      refine ⟨M,?_⟩
      rintro _ ⟨s,h,rfl⟩
      exact hb _ (hr h)
    have hm' (s : ℂ) (k : α) (hk : k ∈ S) (hv' : 0 < (passage w i j s k).re) : k ∈ P := by
      by_cases h₁ : k = i
      · subst k; exact hp i hi hpi
      by_cases h₂ : k = j
      · subst k; exact hp j hj hj'
      rw [passage_other h₁ h₂] at hv'
      exact hp k hk hv'
    have h₀ (s : ℂ) (hs : s ∈ Complex.re ⁻¹' {(0:ℝ)}) : ‖F s‖ ≤ 1 := by
      change s.re = 0 at hs
      apply ih _ (Finset.erase_ssubset (hp i hi hpi)) _ (hr (by rw [hs]; exact ⟨le_rfl,zero_le_one⟩))
      intro k hk hu
      refine Finset.mem_erase.mpr ⟨?_,hm' s k hk hu⟩
      intro hki
      subst k
      rw [passage_left hji.symm,hs,mul_zero] at hu
      exact lt_irrefl _ hu
    have h₁ (s : ℂ) (hs : s ∈ Complex.re ⁻¹' {(1:ℝ)}) : ‖F s‖ ≤ 1 := by
      change s.re = 1 at hs
      apply ih _ (Finset.erase_ssubset (hp j hj hj')) _ (hr (by rw [hs]; exact ⟨zero_le_one,le_rfl⟩))
      intro k hk hu
      refine Finset.mem_erase.mpr ⟨?_,hm' s k hk hu⟩
      intro hki
      subst k
      rw [passage_right hji.symm,hs,sub_self,mul_zero] at hu
      exact lt_irrefl _ hu
    have hc : (((w i).re / ((w i).re + (w j).re) : ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
      change _ ∈ Icc (0:ℝ) 1
      rw [ofReal_re]
      exact ⟨(div_pos hpi hm).le,(div_le_one hm).mpr (by linarith)⟩
    have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hc he.diffContOnCl hbounded h₀ h₁
    unfold F at h
    simpa only [passage_center hm,Real.one_rpow,mul_one] using h

end Quench.Protocol
end
