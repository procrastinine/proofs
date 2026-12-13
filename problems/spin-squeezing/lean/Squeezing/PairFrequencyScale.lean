module

public import Squeezing.PairFrequency
public import Squeezing.PairFrequencyDensity

@[expose] public section

/-!
# Rescaling the sign-paired grid

The exact noise and squared durations become right-endpoint sums
at mesh $(Wt)^\gamma/d$. These identities include all frequencies
in the grid, with no separate estimate near the origin.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter
open scoped Topology

variable {d : ℕ} {N γ W g t J : ℝ}

def mesh (d : ℕ) (γ W t : ℝ) := (W*t)^γ/(d:ℝ)

theorem mesh_pos (hd : 0 < d) (γ : ℝ) (hW : 0 < W) (ht : 0 < t) :
    0 < mesh d γ W t := by unfold mesh; positivity

theorem freq_pos (γ : ℝ) (hW : 0 < W) (j : Fin d) :
    0 < freq d γ W j := by
  have hd := Nat.zero_lt_of_lt j.isLt
  unfold freq
  positivity

theorem freq_mesh (hγ : 0 < γ) (hW : 0 < W) (ht : 0 < t) (j : Fin d) :
    (right (mesh d γ W t) j.val)^(1/γ:ℝ) = freq d γ W j*t := by
  have he : right (mesh d γ W t) j.val =
      (((j.val:ℝ)+1)/(d:ℝ))*(W*t)^γ := by rw [right,mesh]; ring
  rw [he,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul (by positivity),
    mul_one_div_cancel hγ.ne',Real.rpow_one,freq]
  ring

theorem noise_eq (J t : ℝ) : noise J t = t^2*kernel (J*t) := by
  by_cases hj : J = 0
  · simp [noise,hj,kernel_zero,div_eq_mul_inv]
  by_cases ht : t = 0
  · simp [noise,hj,ht]
  rw [noise,ite_eq_right hj,kernel_eq (mul_ne_zero hj ht)]
  field_simp

theorem span_eq (hJ : 0 < J) (ht : 0 < t) :
    span J t ^ 2 = t^2*(1/(max 1 (J*t))^2) := by
  rw [span,ite_eq_right hJ.ne',abs_of_pos hJ]
  rcases le_total (J*t) 1 with h|h
  · rw [max_eq_left h,min_eq_left ((le_div_iff₀' hJ).mpr h)]
    ring
  · rw [max_eq_right h,min_eq_right ((div_le_iff₀' hJ).mpr h)]
    field_simp

theorem scale_eq (hN : 0 < N) (hd : 0 < d) (γ : ℝ) (hW : 0 < W) (ht : 0 < t) :
    2/N * t^2 / t^(2-γ) = (2*(d:ℝ)/N)/W^γ * mesh d γ W t := by
  rw [Real.rpow_sub ht,Real.rpow_two,mesh,Real.mul_rpow hW.le ht.le]
  field_simp

theorem D_eq (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ)
    (hW : 0 < W) (g : ℝ) (ht : 0 < t) :
    D N d γ W g t / t^(2-γ) =
      (2*(d:ℝ)/N)/W^γ * g^2 * sum d (mesh d γ W t) (shape γ) := by
  have he (j : Fin d) : noise (freq d γ W j) t =
      t^2 * shape γ (right (mesh d γ W t) j.val) := by
    rw [noise_eq,shape,freq_mesh hγ hW ht]
  simp_rw [D,he,←Finset.mul_sum]
  rw [sum,show (2*(d:ℝ)/N)/W^γ*g^2*(mesh d γ W t*∑ j : Fin d,
      shape γ (right (mesh d γ W t) j.val)) =
      (2*(d:ℝ)/N)/W^γ*mesh d γ W t*g^2*(∑ j : Fin d,
        shape γ (right (mesh d γ W t) j.val)) by ring,←scale_eq hN hd γ hW ht]
  ring

theorem R2_eq (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ)
    (hW : 0 < W) (ht : 0 < t) :
    R2 N d γ W t / t^(2-γ) =
      1/t^(2-γ) + (2*(d:ℝ)/N)/W^γ * sum d (mesh d γ W t) (cap γ) := by
  have he (j : Fin d) : span (freq d γ W j) t^2 =
      t^2 * cap γ (right (mesh d γ W t) j.val) := by
    rw [span_eq (freq_pos γ hW j) ht,cap,freq_mesh hγ hW ht]
  simp_rw [R2,he,←Finset.mul_sum]
  rw [sum,←mul_assoc ((2*(d:ℝ)/N)/W^γ),←scale_eq hN hd γ hW ht]
  ring

end Squeezing.PairNoise.Frequency
