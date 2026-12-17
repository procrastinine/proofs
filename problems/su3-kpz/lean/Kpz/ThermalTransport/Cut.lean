import Kpz.ThermalTransport.Spatial
import Kpz.Transport.CutIdentity

/-!
# The thermal cut identity

In the Hilbert space of centered observables the norm squared of the
integrated current is the transfer variance. Integrate the continuity
equation on a finite interval and send the second cut to infinity.
Both signs of the displacement contribute. The argument applies to an
equilibrium state without requiring reflection symmetry.
-/

noncomputable section

open Filter Real MeasureTheory
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

/-- Integrate over the two sides of a finite interval, even for a function
which is not invariant under reflection. -/
theorem sum_sides (g : ℤ → ℝ) (L : ℕ) :
    ∑ m ∈ Finset.Icc (-(L:ℤ)) L, g m = g 0 +
      ∑ i ∈ Finset.range L, (g ((i:ℤ)+1) + g (-((i:ℤ)+1))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e : Finset.Icc (-((L+1:ℕ):ℤ)) ((L+1:ℕ):ℤ) =
        insert ((L:ℤ)+1) (insert (-((L:ℤ)+1)) (Finset.Icc (-(L:ℤ)) L)) := by
      ext m
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    have n1 : -((L:ℤ)+1) ∉ Finset.Icc (-(L:ℤ)) L := by
      simp only [Finset.mem_Icc]; omega
    have n2 : (L:ℤ)+1 ∉ insert (-((L:ℤ)+1)) (Finset.Icc (-(L:ℤ)) L) := by
      simp only [Finset.mem_insert,Finset.mem_Icc]; omega
    rw [e,Finset.sum_insert n2,Finset.sum_insert n1,ih,Finset.sum_range_succ]
    ring

/-- The centered spin and the current through bond $(0,1)$ in a stationary,
translation-invariant Hilbert-space realization of the correlations. The
cluster assumption refers to the centered Hilbert space. -/
structure Dynamics (Y : Correlation) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  T : ℤ → H →ₗᵢ[ℂ] H
  spin : ℝ → H
  current : ℝ → H
  zero : ∀ v, T 0 v = v
  add : ∀ x y v, T x (T y v) = T (x+y) v
  mixed : ∀ t x, (⟪spin 0, T x (spin t)⟫_ℂ).re = Y.C t x
  stationary : ∀ t x, (⟪spin t, T x (spin t)⟫_ℂ).re = Y.C 0 x
  continuous : Continuous current
  equation : ∀ t, HasDerivAt spin (T (-1) (current t) - current t) t
  cluster : ∀ v, Tendsto (fun L : ℕ => (⟪v,T L v⟫_ℂ).re) atTop (𝓝 0)

namespace Dynamics

variable {Y : Correlation} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (D : Dynamics Y H)

/-- Change in the unnormalized spin correlation with respect to equilibrium. -/
def diff (Y : Correlation) (t : ℝ) (x : ℤ) := Y.C t x - Y.C 0 x

theorem diff_sum {X : Spectrum} (hf : Y.HasTransform X.S) (t : ℝ) :
    (∑' m, diff Y t m) = 0 := by
  rw [show diff Y t = fun m => Y.C t m - Y.C 0 m from rfl,
    (Y.summable_abs t).of_abs.tsum_sub (Y.summable_abs 0).of_abs,Y.conserved hf t]
  exact sub_self _

theorem diff_summable (Y : Correlation) (t : ℝ) :
    Summable (diff Y t) := (Y.summable_abs t).of_abs.sub (Y.summable_abs 0).of_abs

theorem diff_first (Y : Correlation) (t : ℝ) :
    Summable fun m : ℤ => |(m:ℝ)| * |diff Y t m| := by
  have h := (Y.summable_moment t (p := 1) one_pos (by norm_num)).mul_right Y.χ
  apply h.congr
  intro m
  simp only [Real.rpow_one,Correlation.change,diff,abs_div,abs_of_pos Y.χ_pos]
  rw [mul_assoc,div_mul_cancel₀ _ Y.χ_pos.ne']

theorem re_shift (x : ℤ) (u v : H) :
    (⟪u,D.T x v⟫_ℂ).re = (⟪v,D.T (-x) u⟫_ℂ).re := by
  have h := (D.T (-x)).inner_map_map u (D.T x v)
  rw [D.add,neg_add_cancel,D.zero] at h
  rw [← h, ← inner_conj_symm v, Complex.conj_re]

theorem diff_inner (t : ℝ) (x : ℤ) :
    (⟪D.spin t - D.spin 0,D.T x (D.spin t - D.spin 0)⟫_ℂ).re =
      -(diff Y t x + diff Y t (-x)) := by
  have he : Y.C 0 x = Y.C 0 (-x) := by
    simpa only [D.stationary] using D.re_shift x (D.spin 0) (D.spin 0)
  rw [map_sub, inner_sub_left, inner_sub_right,inner_sub_right]
  simp only [Complex.sub_re,D.stationary,D.mixed]
  rw [D.re_shift x (D.spin t) (D.spin 0), D.mixed]
  dsimp only [diff]
  linarith

/-- Variance of the change of spin on sites $1,\ldots,L$. -/
theorem block_identity {X : Spectrum} (hf : Y.HasTransform X.S) (t : ℝ) (L : ℕ) :
    ‖∑ i ∈ Finset.range L, D.T ((i:ℤ)+1) (D.spin t-D.spin 0)‖^2 =
      2 * ∑' m : ℤ, min |(m:ℝ)| (L:ℝ) * diff Y t m := by
  let v := D.spin t-D.spin 0
  let γ (n : ℕ) := -(diff Y t n + diff Y t (-(n:ℤ)))
  have hγ (i n : ℕ) :
      (⟪D.T ((i:ℤ)+1) v, D.T (((i+n:ℕ):ℤ)+1) v⟫_ℂ).re = γ n := by
    rw [show ((i+n:ℕ):ℤ)+1 = (i:ℤ)+1+n by push_cast; ring,
      ← D.add ((i:ℤ)+1) n v, (D.T _).inner_map_map]
    exact D.diff_inner t n
  induction L with
  | zero => simp
  | succ L ih =>
    have hg : (∑ n ∈ Finset.range L, γ (n+1)) =
        -∑ n ∈ Finset.range L, (diff Y t ((n:ℤ)+1) + diff Y t (-((n:ℤ)+1))) := by
      simpa only [γ, Nat.cast_add, Nat.cast_one] using Finset.sum_neg_distrib
        (s := Finset.range L) (f := fun n : ℕ =>
          diff Y t ((n:ℤ)+1) + diff Y t (-((n:ℤ)+1)))
    rw [Transport.norm_sum_succ_sq (fun i : ℕ => D.T ((i:ℤ)+1) v) γ hγ L, hg,
      Transport.tsum_min_succ (diff Y t) (diff_summable Y t) (diff_first Y t) L,
      diff_sum hf t, sum_sides]
    dsimp only [v] at *
    rw [ih]
    simp only [γ, Nat.cast_zero, neg_zero]
    ring

variable [CompleteSpace H]

/-- Current integrated through the bond from time zero to time $t$. -/
def transfer (t : ℝ) := ∫ u in (0:ℝ)..t, D.current u

theorem integrated_equation (t : ℝ) :
    D.spin t - D.spin 0 = D.T (-1) (D.transfer t) - D.transfer t := by
  let S := (D.T (-1)).toContinuousLinearMap
  have hi := D.continuous.intervalIntegrable (μ := volume) 0 t
  have hj : IntervalIntegrable (fun u => S (D.current u)) volume 0 t :=
    (S.continuous.comp D.continuous).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := D.spin) (fun u _ => D.equation u) (hj.sub hi)
  change (∫ u in (0:ℝ)..t, S (D.current u) - D.current u) = _ at he
  rw [intervalIntegral.integral_sub hj hi, S.intervalIntegral_comp_comm hi] at he
  exact he.symm

theorem integrated_block (t : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, D.T ((i:ℤ)+1) (D.spin t - D.spin 0) =
      D.transfer t - D.T L (D.transfer t) := by
  have h (i : ℕ) :
      D.T ((i:ℤ)+1) (D.spin t - D.spin 0) =
        D.T i (D.transfer t) - D.T ((i+1:ℕ):ℤ) (D.transfer t) := by
    rw [D.integrated_equation, map_sub, D.add, add_neg_cancel_right]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_range_sub'
    (fun i : ℕ => D.T i (D.transfer t)), Nat.cast_zero, D.zero]

/-- Thermal cut identity, with both the susceptibility and the equilibrium
subtraction determined by the two-point function. -/
theorem cut_identity {X : Spectrum} (hf : Y.HasTransform X.S) (t : ℝ) :
    ‖D.transfer t‖^2 = Y.χ * Y.moment 1 t := by
  have he (L : ℕ) : 2*‖D.transfer t‖^2 - 2*(⟪D.transfer t,D.T L (D.transfer t)⟫_ℂ).re =
      2 * ∑' m : ℤ, min |(m:ℝ)| (L:ℝ) * diff Y t m := by
    rw [← D.block_identity hf, D.integrated_block, @norm_sub_sq ℂ, (D.T _).norm_map]
    change _ = ‖D.transfer t‖^2 - 2 * (⟪D.transfer t,D.T L (D.transfer t)⟫_ℂ).re +
      ‖D.transfer t‖^2
    ring
  have hlim : Tendsto (fun L : ℕ => 2 * ∑' m : ℤ, min |(m:ℝ)| (L:ℝ) * diff Y t m)
      atTop (𝓝 (2*‖D.transfer t‖^2 - 2*0)) := by
    simp_rw [← he]
    exact tendsto_const_nhds.sub ((D.cluster (D.transfer t)).const_mul _)
  have hid := tendsto_nhds_unique hlim
    ((Transport.tendsto_tsum_min (diff Y t) (diff_first Y t)).const_mul 2)
  rw [Y.moment_eq]
  simp only [rpow_one, mul_div_cancel₀ _ Y.χ_pos.ne']
  dsimp only [diff] at hid
  linarith

end Dynamics
end Kpz.ThermalTransport
