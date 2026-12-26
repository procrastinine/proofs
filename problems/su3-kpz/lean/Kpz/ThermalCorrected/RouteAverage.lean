import Kpz.ThermalCorrected.WaveRoute
import Kpz.ThermalCorrected.UpperBoxes

/-!
# Convex combinations of transported currents

The derivative estimate and the bounds for primitives are stable under
arbitrary finite mixtures. Only the outgoing current needs a better
bound after averaging.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {I : Type} [Fintype I]

def routeMean (p : I → ℝ) (Y : I → M ι) : M ι := ∑ i, (p i : ℂ) • Y i

omit [Nonempty ι] in
lemma mean_error (p : I → ℝ) (hp : ∑ i, p i = 1) (X Z : I → M ι) :
    spinDeriv H (routeMean p X) - (routeMean p Z - J) =
    routeMean p (fun i => spinDeriv H (X i) - (Z i - J)) := by
  have hp' : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hp
  simp only [spinDeriv, routeMean, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum, Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc,
    smul_sub, ← Finset.sum_smul, hp', one_smul]
  simp only [smul_smul,mul_comm Complex.I]

omit [Nonempty ι] in
lemma mean_norm (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (Y : I → M ι) (h : ∀ i, ‖Y i‖ * r ≤ C) :
    ‖routeMean p Y‖ * r ≤ C := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg r)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i, p i * C := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hn _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i) (hn i)
    _ = C := by rw [← Finset.sum_mul,hp,one_mul]

lemma thermal_mean (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hh : Hᴴ = H) (Y : I → M ι) (h : ∀ i, thermalNorm H β (Y i) ≤ C) :
    thermalNorm H β (routeMean p Y) ≤ C := by
  rw [thermalNorm_rep _ _ _ hh,routeMean,map_sum]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ i, p i * C := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← thermalNorm_rep _ _ _ hh,thermalNorm_smul _ _ _ hh,
        Complex.norm_real, Real.norm_of_nonneg (hn _)]
      exact mul_le_mul_of_nonneg_left (h i) (hn i)
    _ = C := by rw [← Finset.sum_mul,hp,one_mul]

private lemma mean_square {X : M ι} (hh : Hᴴ = H) {p : ℝ}
    (h : thermalNorm H β X ≤ C*(r:ℝ)^p*Real.sqrt N) :
    (gibbs H β (Xᴴ*X)).re ≤ N*(C*(r:ℝ)^p)^2 := by
  rw [← thermalNorm_sq _ _ _ hh]
  refine (pow_le_pow_left₀ (thermalNorm_nonneg _ _ _) h 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]

/-- Combining rows with common physical dynamics and a common stationary state. -/
theorem SmallWave.of_means {k : ℝ} {D W : M ι} {field : Option (One d)}
    (hv : StateView η q B r N k H D W field) (p : I → ℝ)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (X Z : Bool → I → M ι)
    (he : ∀ b i, ‖spinDeriv H (X b i) - (Z b i - side W b)‖ * r ≤ C*Real.sqrt N)
    (hs : ∀ b i, thermalNorm D β (X b i) ≤ C*(r:ℝ)^(2/3+ε)*Real.sqrt N)
    (hz : ∀ b, thermalNorm D β (routeMean p (Z b)) ≤ C*(r:ℝ)^(-1/3+ε)*Real.sqrt N) :
    SmallWave η q β B C ε k r N field := by
  refine ⟨ι,inferInstance,inferInstance,inferInstance,H,D,W,fun b => routeMean p (X b),
    fun b => routeMean p (Z b),hv,?_,?_,?_⟩
  · intro b
    rw [mean_error p hp]
    exact mean_norm p hp hn _ (he b)
  · exact fun b => mean_square hv.herm (thermal_mean p hp hn hv.herm _ (hs b))
  · exact fun b => mean_square hv.herm (hz b)

theorem SmallWave.of_average {k : ℝ} {W : M ι}
    (hv : View η q B r (r^a) k H W) (p : I → ℝ)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (R : ∀ b, I → Route H (side W b))
    (hs : ∀ b i, (R b i).Sizes β C ε m r (r^a))
    (hz : ∀ b, thermalNorm H β (routeMean p fun i => (R b i).image β) ≤
       C*(r:ℝ)^(-1/3+ε)*Real.sqrt (↑(r^a)))
    (hc : 1 ≤ C) (hr : 1 ≤ r) (ha : 4 ≤ a) (ha' : a ≤ 2^m)
    (he : 0 ≤ ε) (hN : 2*|β|^3*C^2 ≤ (↑(r^a):ℝ)) :
    SmallWave η q β B (3*C*(|β|+1)) ε k r (r^a) := by
  let X := fun b i => (R b i).adjusted β
  let Z := fun b i => (R b i).image β
  refine SmallWave.of_means hv.thermal p hp hn X Z ?_ ?_ ?_
  · exact fun b i => (hs b i).error hc (le_self_pow₀ hr (by omega)) (one_le_pow₀ hr)
  · exact fun b i => (hs b i).adjusted_norm hv.herm hc hr ha' he hN
  · intro b
    refine (hz b).trans ?_
    have hC : C ≤ 3*C*(|β|+1) := by nlinarith [abs_nonneg β]
    gcongr

end Kpz.ThermalTransport.FiniteRow
