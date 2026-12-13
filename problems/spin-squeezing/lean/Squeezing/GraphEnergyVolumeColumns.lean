module

public import Squeezing.GraphEnergyVolumeCount

@[expose] public section

/-!
# Simultaneous tests with column-dependent shifts

Each column can start at a different vertical offset, since the
one-dimensional Gaussian sum is uniform in its center.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

variable {ι : Type} {M L : ℕ}


def column (d : Fin M → ℝ) (f g : ι → ℝ) (i : Fin M) (j : Fin L) (z : ι) :=
  (f z-i.val)^2 + (g z-(d i+j.val))^2

theorem column_sum (L : ℕ) (d : Fin M → ℝ) (f g : ι → ℝ) (z : ι) :
    (∑ i : Fin M, ∑ j : Fin L, Real.exp (-column d f g i j z)) ≤ lineCost^2 := by
  have he (i : Fin M) (j : Fin L) : Real.exp (-column d f g i j z) =
      Real.exp (-((i.val-f z)^2)) * Real.exp (-((j.val-(g z-d i))^2)) := by
    rw [←Real.exp_add,column]
    congr 1
    ring
  simp only [he,←mul_sum]
  apply (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (line_sum L (g z-d i)) (Real.exp_pos (-((i.val-f z)^2))).le).trans
  rw [←sum_mul,sq lineCost]
  exact mul_le_mul_of_nonneg_right (line_sum M _) lineCost_pos.le

variable [Fintype ι] {q : ι → ℝ}

theorem column_weight (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1)
    (L : ℕ) (d : Fin M → ℝ) (f g : ι → ℝ) :
    (∑ i : Fin M, ∑ j : Fin L, weight q (column d f g i j)) ≤ lineCost^2 := by
  let W := fun (i : Fin M) (j : Fin L) (z : ι) => q z * Real.exp (-column d f g i j z)
  have he : (∑ i, ∑ j, ∑ z, W i j z) = ∑ z, ∑ i, ∑ j, W i j z := by
    rw [←sum_comm (s:=univ) (t:=univ) (f:=fun i z => ∑ j, W i j z)]
    exact sum_congr rfl fun _ _ => sum_comm
  change (∑ i, ∑ j, ∑ z, W i j z) ≤ _
  rw [he]
  simp only [W,←mul_sum]
  apply (sum_le_sum (s:=univ) fun z _ =>
    mul_le_mul_of_nonneg_left (column_sum L d f g z) (hq z).le).trans_eq
  rw [←sum_mul,ht,one_mul]

theorem select_column (hM : 0 < M) (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t)
    (hs : t ≤ (M:ℝ)*L) (d : Fin M → ℝ)
    (hq : ∀ i, 0 < q i) (hq' : ∑ i, q i = 1) (f g : ι → ℝ) :
    ∃ (i : Fin M) (j : Fin L), t * weight q (column d f g i j) ≤ lineCost^2 := by
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero L := ⟨hL.ne'⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin M))) univ_nonempty fun i _ =>
    sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin L))) univ_nonempty fun j _ => h i j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at hh
  have hu := mul_le_mul_of_nonneg_left (column_weight hq hq' L d f g) ht
  linarith only [hh,hu,mul_le_mul_of_nonneg_right hs (sq_nonneg lineCost)]

end Squeezing.GraphEnergy.Volume
