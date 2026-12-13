module

public import Squeezing.GraphEnergyRegularCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# The shortest Euclidean distance on a finite cubic torus

The number of sites at distance at most r is bounded by (4r)^d
for every r ≥ 1, uniformly in the side length. The deliberately
loose constant keeps the counting valid beyond half the side length.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

abbrev Point (d L : ℕ) := Fin d → Fin L

variable {N d L : ℕ} {r : ℝ}

def step (x : Fin L) := min x.val (L-x.val)

def radius (x : Point d L) : ℝ := Real.sqrt (∑ i, (step (x i):ℝ)^2)

def interval (L : ℕ) (r : ℝ) := univ.filter fun x : Fin L => (step x:ℝ) ≤ r

def ball (d L : ℕ) (r : ℝ) := univ.filter fun x : Point d L => radius x ≤ r

theorem point_card (d L : ℕ) : Fintype.card (Point d L) = L^d := by
  simp [Point]

theorem site_count (e : Fin N ≃ Point d L) : N = L^d := by
  simpa only [Fintype.card_fin,point_card] using Fintype.card_congr e

theorem step_lower [NeZero L] {x : Fin L} (hx : x ≠ 0) : 1 ≤ step x := by
  have hx' : x.val ≠ 0 := fun h => hx (Fin.ext h)
  unfold step
  omega

theorem step_neg [NeZero L] (x : Fin L) : step (-x) = step x := by
  by_cases h : x = 0
  · simp [h]
  rw [step,step,Fin.val_neg,ite_eq_right h]
  omega

theorem radius_neg [NeZero L] (x : Point d L) : radius (-x) = radius x := by
  simp only [radius,Pi.neg_apply,step_neg]

theorem coord_le (x : Point d L) (i : Fin d) : (step (x i):ℝ) ≤ radius x :=
  Real.le_sqrt_of_sq_le (single_le_sum (f:=fun j => (step (x j):ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

theorem radius_lower [NeZero L] {x : Point d L} (hx : x ≠ 0) : 1 ≤ radius x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine le_trans ?_ (coord_le x i)
  exact_mod_cast step_lower (show x i ≠ 0 from hi)

theorem radius_upper (x : Point d L) : radius x ≤ d*(L:ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hh : ∑ i, (step (x i):ℝ)^2 ≤ ∑ _i : Fin d, (L:ℝ)^2 := by
    apply sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr ((min_le_left _ _).trans (x i).isLt.le)) 2
  refine hh.trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d)
    (sq_nonneg _)

theorem interval_size (L : ℕ) (hr : 1 ≤ r) :
    ((interval L r).card:ℝ) ≤ 4*r := by
  let S := range (⌊r⌋₊+1)
  have hh : (interval L r).image Fin.val ⊆ S ∪ S.image (fun i => L-i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have he := Nat.le_floor (mem_filter.mp hj).2
    rcases min_le_iff.mp he with h | h
    · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨L-j.val,mem_range.mpr (by omega),by omega⟩))
  have he := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [card_image_of_injective _ Fin.val_injective] at he
  have ht : ((interval L r).card:ℝ) ≤ (⌊r⌋₊:ℝ)+1+((⌊r⌋₊:ℝ)+1) := by
    unfold S at he
    rw [card_range] at he
    exact_mod_cast he
  linarith only [hr,ht,Nat.floor_le (zero_le_one.trans hr)]

theorem ball_size (d L : ℕ) (hr : 1 ≤ r) :
    ((ball d L r).card:ℝ) ≤ (4*r)^d := by
  have hh : ball d L r ⊆ Fintype.piFinset (fun _ : Fin d => interval L r) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨mem_univ _,(coord_le x i).trans (mem_filter.mp hx).2⟩
  have ht := card_le_card hh
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at ht
  exact le_trans (by exact_mod_cast ht) (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (interval_size L hr) d)

end Squeezing.GraphEnergy.Torus
