import Kpz.ThermalHierarchy.SquareWave
import Kpz.ThermalTransport.Wave
import Kpz.ThermalTransport.Cut

/-!
# A first moment test in real space

Averaging the finite-volume Cauchy inequality for staggered square waves
gives a bound on a triangularly weighted correlation. This inequality
uses only stationarity, translation invariance and summability. The
weights on the two sides are translates of the same triangle.
-/

noncomputable section

open Filter Finset Kpz.Setting Kpz.ThermalTransport
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalHierarchy.SquareWave

def cesaro (g : ℤ → ℝ) (L : ℕ) :=
  (∑ i ∈ range L, ∑ j ∈ range L, g ((j:ℤ)-i)) / L

theorem cesaro_limit {g : ℤ → ℝ} (hg : Summable g) :
    Tendsto (cesaro g) atTop (𝓝 (∑' x, g x)) := by
  have h : Tendsto (fun L : ℕ => ∑' x, (cN L x / L : ℝ) * g x)
      atTop (𝓝 (∑' x, g x)) := by
    refine tendsto_tsum_of_dominated_convergence hg.norm (fun x => ?_) ?_
    · simpa only [one_mul] using (tendsto_cN x).mul_const (g x)
    filter_upwards [eventually_gt_atTop 0] with L hL x
    rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one
      (show (0:ℝ) < L by positivity)).mpr (by exact_mod_cast cN_le L x))
  apply h.congr'
  refine Eventually.of_forall fun L => ?_
  apply Complex.ofReal_injective
  simp only [cesaro,Complex.ofReal_tsum,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  rw [Equilibrium.lag_sum (fun x => (g x:ℂ)),← tsum_div_const]
  exact tsum_congr fun x => by ring

variable {Y : Correlation} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (D : Dynamics Y H) {N : ℕ}

def packet (N L : ℕ) (a : ℤ) (t : ℝ) : H :=
  ∑ i ∈ range L, (sign N (a+i):ℂ) • D.T i (D.spin t)

def weighted (N : ℕ) (a : ℤ) (t : ℝ) (Y : Correlation) (x : ℤ) :=
  triangle N (x+a) * Y.C t x

theorem summable (N : ℕ) (a : ℤ) (t : ℝ) (Y : Correlation) :
    Summable (weighted N a t Y) := by
  apply Summable.of_norm_bounded (Y.summable_abs t)
  intro x
  rw [weighted,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (bound _ _)

theorem packet_pair (hN : 0 < N) {s t u : ℝ}
    (hg : ∀ x, (⟪D.spin s, D.T x (D.spin t)⟫_ℂ).re = Y.C u x)
    (a b : ℤ) (L : ℕ) :
    (∑ y ∈ range (2*N), (⟪packet D N L (y+a) s,packet D N L (y+b) t⟫_ℂ).re) / L =
      2*N * cesaro (weighted N (b-a) u Y) L := by
  have ht (i j : ℕ) :
      (⟪D.T i (D.spin s), D.T j (D.spin t)⟫_ℂ).re = Y.C u (j-i) := by
    rw [← (D.T (-(i:ℤ))).inner_map_map,D.add,D.add,neg_add_cancel,D.zero,← sub_eq_neg_add,hg]
  simp only [packet,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_sum,Complex.re_ofReal_mul,ht]
  rw [cesaro,← mul_div_assoc]
  congr 1
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc,← sum_mul, add_assoc]
  rw [average hN,weighted,← mul_assoc]
  rw [show a + i - (b + j) = -((j:ℤ) - i + (b - a)) by omega,even hN]

omit D in
theorem packet_cauchy (v w : H) :
    2 * |(⟪v,w⟫_ℂ).re| ≤ (⟪v,v⟫_ℂ).re + (⟪w,w⟫_ℂ).re := by
  have hv : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hw : (⟪w,w⟫_ℂ).re = ‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hv,hw]
  nlinarith [sq_nonneg (‖v‖ - ‖w‖),
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v w)]

include D

theorem finite (hN : 0 < N) (a : ℤ) (t : ℝ) (L : ℕ) :
    |cesaro (weighted N a t Y) L| ≤ cesaro (weighted N 0 0 Y) L := by
  have h1 := packet_pair D hN (D.mixed t) 0 a L
  have h2 := packet_pair D hN (D.stationary 0) 0 0 L
  have h3 := packet_pair D hN (D.stationary t) a a L
  rw [sub_zero] at h1
  rw [sub_self] at h2 h3
  let v (y : ℕ) := packet D N L (y+0) 0
  let w (y : ℕ) := packet D N L (y+a) t
  have h : 2 * |(∑ y ∈ range (2*N), (⟪v y,w y⟫_ℂ).re) / L| ≤
      (∑ y ∈ range (2*N), (⟪v y,v y⟫_ℂ).re) / L +
      (∑ y ∈ range (2*N), (⟪w y,w y⟫_ℂ).re) / L := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L),← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun y _ => packet_cauchy _ _
  unfold v w at h
  have hp : (0:ℝ) < 2*N := by positivity
  rw [h1,h2,h3,abs_mul,abs_of_pos hp] at h
  exact (mul_le_mul_iff_right₀ hp).mp (by linarith)

theorem test (hN : 0 < N) (a : ℤ) (t : ℝ) :
    |∑' x, weighted N a t Y x| ≤ ∑' x, weighted N 0 0 Y x :=
  le_of_tendsto_of_tendsto (cesaro_limit (summable _ _ _ _)).abs
    (cesaro_limit (summable _ _ _ _)) (Eventually.of_forall (finite D hN a t))

end Kpz.ThermalHierarchy.SquareWave
