module

public import Mbl.Heisenberg.Search

/-!
# Locating intervals on both sides of a spin
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Finset Filter Mbl.Intervals Mbl.Probability.Front Mbl.Limits.CutScale
open scoped Topology Function

theorem box_tendsto : Tendsto box atTop atTop := by
  apply tendsto_atTop.2
  intro S
  change ∀ᶠ n : ℕ in atTop, S ⊆ box n
  suffices ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, i ∈ box n from this.mono fun _ h _ hi => h _ hi
  apply (Finset.eventually_all S).mpr
  intro i _
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  simp only [box, mem_Icc]
  omega

theorem box_contains (S : Finset ℤ) : ∀ᶠ n : ℕ in atTop, S ⊆ box n :=
  box_tendsto.eventually (eventually_ge_atTop S)

variable {W b g C : ℝ} {l₀ : ℕ}

/-- Tests at any prescribed set of lengths. This also works when only
a finite number of lengths are available. -/
theorem search_pair {P : ℕ → Prop} (hb : 0 < b) (hl : 0 < l₀)
    {ε : ℕ → ℝ} (h : ∀ l : ℕ, l₀ ≤ l → P l → BlockEstimate W l (Real.exp (-b*l)) (ε l)) :
    ∀ᵐ ω ∂disorder, ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, l₀ ≤ l → P l → ∃ x y : ℤ,
      x + l < -(l : ℤ) ∧ (l : ℤ) ≤ y ∧
      (-(x : ℝ)) ≤ K * (l : ℝ)^2 * Real.exp (b*l) ∧
      (y : ℝ) + l ≤ K * (l : ℝ)^2 * Real.exp (b*l) ∧
      ∀ᶠ n : ℕ in atTop, Insulating (box n) W ω x l (ε l) ∧
        Insulating (box n) W ω y l (ε l) := by
  obtain ⟨Y,_,hY⟩ := search_intervals hb hl h
    (fun l j => -(l : ℤ) - 1 - (j+1 : ℤ)*l) (fun l _ => grid_disjoint_left _ _)
  obtain ⟨Z,_,hZ⟩ := search_intervals hb hl h (fun l j => l + j*(l : ℤ))
    (fun l _ => grid_disjoint _ _)
  filter_upwards [hY,hZ] with ω hy hz
  refine ⟨2 + (Y ω : ℝ) + Z ω, ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) (Y ω),Nat.cast_nonneg (α := ℝ) (Z ω)]
  intro l hl' hp
  obtain ⟨j,hj,hD⟩ := hy l hl' hp
  obtain ⟨k,hk,hE⟩ := hz l hl' hp
  let x := -(l : ℤ) - 1 - (j+1 : ℤ)*l
  let y := (l : ℤ) + k*(l : ℤ)
  have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl.trans_le hl'
  have he : 1 ≤ Real.exp (b*l) := Real.one_le_exp_iff.mpr (by positivity)
  have hr : (l : ℝ) ≤ (l : ℝ)^2 * Real.exp (b*l) :=
    (le_self_pow₀ hl1 (by norm_num : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) he)
  have hy0 : 0 ≤ (Y ω : ℝ) * (l : ℝ)^2 * Real.exp (b*l) := by positivity
  have hz0 : 0 ≤ (Z ω : ℝ) * (l : ℝ)^2 * Real.exp (b*l) := by positivity
  refine ⟨x,y,?_,?_,?_,?_,?_⟩
  · dsimp [x]
    rw [add_mul,one_mul]
    have h0 := mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg l)
    omega
  · exact le_add_of_nonneg_right (by positivity)
  · dsimp [x]
    push_cast
    linarith
  · dsimp [y]
    push_cast
    linarith
  · filter_upwards [box_contains (Finset.Ioc x (x+l)),box_contains (Finset.Ioc y (y+l))]
      with n hn hn'
    exact ⟨hD _ hn,hE _ hn'⟩

theorem IntervalBounds.paired (h : IntervalBounds W b g C l₀)
    (hb : 0 < b) (hl : 0 < l₀) :
    ∀ᵐ ω ∂disorder, ThermalPair W ω b (g+1) C l₀ := by
  filter_upwards [search_pair (P := fun _ => True) (ε := fun l => C * Real.exp (-(g+1)*l))
    hb hl (fun l hl' _ => h l hl')] with ω hω
  obtain ⟨K,hK,hh⟩ := hω
  exact ⟨K,hK,fun l hl' => hh l hl' trivial⟩

theorem IntervalBounds.near (h : IntervalBounds W b g C l₀)
    (hb : 0 < b) (hC : 0 ≤ C) (hl : 0 < l₀) (x : ℤ) :
    ∃ Y : (ℤ → ℝ) → ℕ, TailBound Y ∧
      ∀ᵐ ω ∂disorder, ∀ l : ℕ, l₀ ≤ l →
        ∀ a d : ℤ, x ∈ Finset.Icc a d →
        NearCut (Finset.Icc a d) W ω x ((Y ω : ℝ) * (l : ℝ)^2 * Real.exp (b*l))
          (C * Real.exp (-g*l)) := by
  have hh (l : ℕ) (hl' : l₀ ≤ l) (_ : True) :
      BlockEstimate W l (Real.exp (-b*l))
        (C * Real.exp (-g*l) * Real.exp (-(l : ℝ))) := by
    rw [mul_assoc, ← Real.exp_add, show -g*l + -(l : ℝ) = -(g+1)*l by ring]
    exact h l hl'
  obtain ⟨Y,hY,hq⟩ := search_right (P := fun _ => True) (ε := fun l => C * Real.exp (-g*l))
    hb hl (fun _ _ _ => by positivity) hh x
  exact ⟨Y,hY,hq.mono fun _ hω l hl' => hω l hl' trivial⟩

end Mbl.Heisenberg
