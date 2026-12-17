import Kpz.ModeExclusion.PulseRaw

/-!
# Weighted approximation of Hamiltonian motion by a sampled product

For an arbitrary lattice resolution N the logarithm in the spectral
error is evaluated only at a smaller reference resolution N₀. The
shift used in the filter must agree at both resolutions.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
open JointRows
variable [NeZero (d-1)]

variable {N₀ H₀ L₀ : ℝ} {m j : ℕ}

def weightedBudget (A H L u a H₀ N₀ ε t K : ℝ) (m : ℕ) :=
  ((1+a)*directCost H₀ N₀ ε t K m + (48*a+4*pinningError A H L u a))/(1-a)

theorem Reference.weighted (h : Reference J hb H δ A u N)
    (h₀ : Reference J hb H δ A u N₀)
    (hv : 4 < v) (hv' : v ≤ u) (ha : 0 < a) (ha' : a < 1)
    (hL : 2+|t|+|t| ≤ L) (hm : m ≤ N₀^2) (hm' : 1 ≤ m)
    (he : N^2 = j*N₀^2) (hK : 1 ≤ K) (hK' : K ≤ N₀^(1/10:ℝ))
    (hw : LatticeTest J C B H₀ L₀ N₀ v⁻¹) :
    weightedCost κ N (meshWeight m j) (J.relativeMean hb hw.window.positive N 0 t) ≤
      weightedBudget A H L u a H₀ N₀ v⁻¹ t K m := by
  have hs := h.mesh h₀ hv hv' ha (by rwa [abs_neg] : 2+|-t|+|t| ≤ L) hm hm' he
  simp only [translatedList] at hs
  rw [weightedBudget,le_div_iff₀ (by linarith : 0 < 1-a),mul_comm]
  simp only [relativeMean,neg_zero]
  refine hs.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  simpa only [relativeMean,neg_zero] using hw.weighted hK hK' m t

end Kpz.ModeExclusion

