module

public import Squeezing.GraphEnergyVolumeGrid
public import Squeezing.GraphEnergyVolumeTest

@[expose] public section

/-!
# A grid point of small reference weight

Both observed coordinates are jointly distributed under a single
reference state. Counting the tests against this one distribution
finds a high-cost event for the reference, while the product trial
at the selected grid point will see a bounded measurement error.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

variable {N : ℕ} {u v p x y r t s : ℝ}

variable {ι : Type} {q : ι → ℝ}

def penalty (f g : ι → ℝ) (i j : ℕ) (z : ι) := (f z-i)^2 + (g z-j)^2

theorem plane_sum (M : ℕ) (f g : ι → ℝ) (z : ι) :
    (∑ i : Fin M, ∑ j : Fin M, Real.exp (-penalty f g i.val j.val z)) ≤ lineCost^2 := by
  have he (i j : Fin M) : Real.exp (-penalty f g i.val j.val z) =
      Real.exp (-((i.val-f z)^2)) * Real.exp (-((j.val-g z)^2)) := by
    rw [penalty,sub_sq_comm (f z),sub_sq_comm (g z),neg_add,Real.exp_add]
  simp only [he,←mul_sum,←sum_mul,sq lineCost]
  exact mul_le_mul (line_sum M _) (line_sum M _) (by positivity) lineCost_pos.le

variable [Fintype ι]

theorem weight_sum (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1) (M : ℕ) (f g : ι → ℝ) :
    (∑ i : Fin M, ∑ j : Fin M, weight q (penalty f g i.val j.val)) ≤ lineCost^2 := by
  let W := fun (i j : Fin M) (z : ι) => q z * Real.exp (-penalty f g i.val j.val z)
  have he : (∑ i : Fin M, ∑ j : Fin M, ∑ z, W i j z) = ∑ z, ∑ i, ∑ j, W i j z := by
    rw [←sum_comm (s:=univ) (t:=univ) (f:=fun i z => ∑ j, W i j z)]
    exact sum_congr rfl fun _ _ => sum_comm
  change (∑ i : Fin M, ∑ j : Fin M, ∑ z, W i j z) ≤ _
  rw [he]
  simp only [W,←mul_sum]
  apply (sum_le_sum (s:=univ) fun z _ =>
    mul_le_mul_of_nonneg_left (plane_sum M f g z) (hq z).le).trans_eq
  rw [←sum_mul,ht,one_mul]

theorem select (hn : 0 < N) (u : ℝ) (hq : ∀ i, 0 < q i)
    (ht : ∑ i, q i = 1) (f g : ι → ℝ) :
    ∃ i j : Fin (side N u), width N u * weight q (penalty f g i.val j.val) ≤ 4*lineCost^2 := by
  let M := side N u
  let : NeZero M := ⟨(side_pos N u).ne'⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin M))) univ_nonempty fun i _ =>
    sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin M))) univ_nonempty fun j _ => h i j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at hh
  have hu := mul_le_mul_of_nonneg_left (weight_sum hq ht M f g) (width_pos hn u).le
  have hs : width N u ≤ 4*(M:ℝ)^2 := side_sq hn u
  linarith only [hh,hu,mul_le_mul_of_nonneg_right hs (sq_nonneg lineCost)]

end Squeezing.GraphEnergy.Volume
