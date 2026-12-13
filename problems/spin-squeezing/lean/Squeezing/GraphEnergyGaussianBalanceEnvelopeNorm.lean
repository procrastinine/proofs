module

public import Squeezing.GraphEnergyGaussianBalanceEnvelope

@[expose] public section

/-!
# Controlling the central value of the largest norm

At the central charge the largest norm agrees with that of a single
fixed measurement. Their difference can be controlled by the anchored
Gaussian inequality, since its value at that charge is zero.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


theorem anchored_difference (hn : 0 < N) (ht : 0 < β*a)
    {x y G : ℕ → ℝ} (h : x (N/2) = y (N/2))
    (hx : ∀ i ∈ range N, gradient N β a x i ^ 2 ≤ G i)
    (hy : ∀ i ∈ range N, gradient N β a y i ^ 2 ≤ G i) :
    ∑ i ∈ range (N+1), x i ^ 2 ≤
      2*(pathCost N (β*a) * (4*∑ i ∈ range N, G i) + ∑ i ∈ range (N+1), y i ^ 2) := by
  let z := fun i => x i-y i
  have hz : anchor N (β*a) z = 0 := by simp [anchor,z,h]
  have hh := anchored hn ht z
  rw [hz] at hh
  simp only [zero_mul,sub_zero] at hh
  have hg (i) (hi : i ∈ range N) : gradient N β a z i ^ 2 ≤ 4 * G i := by
    rw [show gradient N β a z i = gradient N β a x i-gradient N β a y i by
      simp only [gradient,z]; ring]
    linarith only [square_pair (gradient N β a x i) (gradient N β a y i),hx i hi,hy i hi]
  have he (i) : x i ^ 2 ≤ 2*(z i ^ 2 + y i ^ 2) := by
    unfold z
    linarith only [sq_nonneg (x i-2*y i)]
  apply (sum_le_sum (s:=range (N+1)) fun i _ => he i).trans
  rw [←mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  apply hh.trans
  have hh' := sum_le_sum hg
  rw [←mul_sum] at hh'
  exact mul_le_mul_of_nonneg_left hh' (by unfold pathCost; positivity)

set_option maxHeartbeats 550000 in
theorem envelope (hn : 0 < N) (ht : 0 < β*a) (x : ℕ → ι → ℕ → ℝ)
    {B : ℝ} {G : ℕ → ℝ}
    (hb : ∀ j, ∑ l, ∑ i ∈ range (N+1), x j l i ^ 2 ≤ B)
    (hg : ∀ j i, i ∈ range N → ∑ l, gradient N β a (x j l) i ^ 2 ≤ G i) :
    ∃ e : ℕ → ℝ,
      (∀ i ∈ range (N+1), ∑ l, x i l i ^ 2 ≤ e i ^ 2) ∧
      (∑ i ∈ range (N+1), e i ^ 2 ≤ 2*(pathCost N (β*a) * (4*∑ i ∈ range N, G i) + B)) ∧
      ∑ i ∈ range N, gradient N β a e i ^ 2 ≤ ∑ i ∈ range N, G i := by
  have hn' : (range (N+1)).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  choose b hb' hmax using fun i =>
    exists_max_image (range (N+1)) (fun j => size (x j) i) hn'
  let e := fun i => size (x (b i)) i
  have hx (j i : ℕ) (hi : i ∈ range N) :
      gradient N β a (size (x j)) i ^ 2 ≤ G i :=
    (size_gradient _ _).trans (hg j i hi)
  have he (i : ℕ) (hi : i ∈ range N) : gradient N β a e i ^ 2 ≤ G i :=
    max_gradient (b:=b) (x:=fun j => size (x j))
      (fun j k => hmax j (b k) (hb' k)) (fun j => hx (b j) i hi)
  refine ⟨e,fun i hi => ?_,?_,sum_le_sum he⟩
  · rw [←size_square (x i) i]
    exact pow_le_pow_left₀ (size_nonneg _ _) (hmax i i hi) 2
  have h₀ : e (N/2) = size (x (b (N/2))) (N/2) := rfl
  apply (anchored_difference hn ht (x:=e) (y:=size (x (b (N/2)))) (G:=G)
    h₀ he (hx (b (N/2)))).trans
  have hy := hb (b (N/2))
  rw [sum_comm] at hy
  simp only [size_square]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) (by norm_num)


end Squeezing.GraphEnergy.Gaussian.Balance
