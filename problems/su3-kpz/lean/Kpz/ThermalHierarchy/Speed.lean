import Kpz.ThermalHierarchy.FirstMoment
import Kpz.ThermalHierarchy.PacketBound
import Kpz.ThermalTransport.Representation

/-!
# A sharp bound for the velocity from the propagation cone

Fix v above the propagation speed. At t = N/v two square waves
separated by N sites test the entire first moment inside the cone.
Outside it, a summable majorant of the weighted correlation is enough.
All estimates here are independent of any scaling limit.
-/

noncomputable section

open Filter Kpz.ThermalTransport
open scoped Topology InnerProductSpace

namespace Kpz.ThermalHierarchy

/-- A first-moment tail uniform in time outside the cone of speed v.
The majorant may depend on the equilibrium state. -/
def Cone (Y : Correlation) (v : ℝ) : Prop :=
  ∃ f : ℤ → ℝ, Summable f ∧ ∀ t (x : ℤ), v * |t| < |(x:ℝ)| → |(x:ℝ)| * |Y.C t x| ≤ f x

theorem cone_of_exp {Y : Correlation} {v c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (h : ∀ t (x : ℤ), v * |t| < |(x:ℝ)| →
        |Y.C t x| ≤ B * Real.exp (-(c * |(x:ℝ)|))) : Cone Y v := by
  refine ⟨_,summable_exp_weight hc hB,fun t x hx => ?_⟩
  exact mul_le_mul (by nlinarith [sq_nonneg (|(x:ℝ)| - 1),sq_abs (x:ℝ)])
    (h t x hx) (abs_nonneg _) (by positivity)

namespace SquareWave

variable {Y : Correlation} {N : ℕ} {v : ℝ}

theorem tendsto_triangle (x : ℤ) : Tendsto (fun N => triangle N x) atTop (𝓝 1) := by
  have he (N : ℕ) : triangle N x = triangle N |x| := by
    rcases Nat.eq_zero_or_pos N with rfl|hN
    · simp [triangle]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,even hN]
  have ht : Tendsto (fun N : ℕ => 1 - ((|x|:ℤ):ℝ) / N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := ((|x|:ℤ):ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop x.natAbs] with N hN
  rw [he,linear (by omega) (abs_nonneg _) (by rw [abs_le]; omega)]

theorem equilibrium (Y : Correlation) :
    Tendsto (fun N => ∑' x, weighted N 0 0 Y x) atTop (𝓝 Y.χ) := by
  refine tendsto_tsum_of_dominated_convergence (Y.summable_abs 0)
    (fun x => ?_) (Eventually.of_forall fun N x => ?_)
  · simpa only [weighted,one_mul,add_zero] using (tendsto_triangle x).mul_const (Y.C 0 x)
  · rw [weighted,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (bound _ _)

def error (Y : Correlation) (v : ℝ) (N : ℕ) (x : ℤ) :=
  (x:ℝ) * Y.C (N/v) x - N * weighted N (-N) (N/v) Y x

theorem error_zero (Y : Correlation) (v : ℝ) (hN : 0 < N) {x : ℤ}
    (hx : |x| ≤ (N:ℤ)) : error Y v N x = 0 := by
  rw [error,weighted,← mul_assoc,show x + -(N:ℤ) = -(N-x) by omega,
    even hN,stagger hN hx,sub_self]

theorem tail (hv : 0 < v) (h : Cone Y v) :
    Tendsto (fun N => ∑' x, error Y v N x) atTop (𝓝 0) := by
  obtain ⟨f,hf,he⟩ := h
  have hz : (0:ℝ) = ∑' _ : ℤ, (0:ℝ) := by simp
  rw [hz]
  refine tendsto_tsum_of_dominated_convergence (hf.abs.mul_left 2) (fun x => ?_) ?_
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop x.natAbs] with N hN
    exact (error_zero Y v (by omega) (x := x) (by rw [abs_le]; omega)).symm
  filter_upwards [eventually_gt_atTop 0] with N hN x
  by_cases hx : |x| ≤ (N:ℤ)
  · rw [error_zero Y v hN hx,norm_zero]
    positivity
  have hl : (N:ℝ) < |(x:ℝ)| := by exact_mod_cast lt_of_not_ge hx
  have hs : v * |(N:ℝ)/v| = N := by rw [abs_of_pos (by positivity),mul_div_cancel₀ _ hv.ne']
  have ha := he (N/v) x (by rwa [hs])
  rw [Real.norm_eq_abs,error,weighted,← mul_assoc,← sub_mul,abs_mul]
  calc
    _ ≤ (|(x:ℝ)| + |N * triangle N (x + -N)|) * |Y.C (N/v) x| :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
    _ ≤ (|(x:ℝ)| + |(x:ℝ)|) * |Y.C (N/v) x| := by
      rw [abs_mul (N:ℝ),abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
        ((mul_le_of_le_one_right (Nat.cast_nonneg _) (bound _ _)).trans hl.le)) (abs_nonneg _)
    _ ≤ _ := by rw [← two_mul,mul_assoc]; gcongr; exact ha.trans (le_abs_self _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} (A : Charge E)

theorem dynamic (hv : 0 < v) (h : Cone A.correlation v) :
    Tendsto (fun N : ℕ => ∑' x, weighted N (-N) (N/v) A.correlation x) atTop
      (𝓝 (A.drift / v)) := by
  have ht := (tail hv h).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_const_nhds (x := A.drift/v)).sub ht
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hsum : Summable (fun x : ℤ => (x:ℝ) * A.correlation.C (N/v) x) := by
    refine Summable.of_norm_bounded (A.correlation.summable (N/v)) fun x => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (|(x:ℝ)|-1),sq_abs (x:ℝ)]) (abs_nonneg _)
  simp only [error]
  rw [hsum.tsum_sub ((summable N (-N) (N/v) A.correlation).mul_left (N:ℝ)),
    A.first_moment,tsum_mul_left]
  have hp : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The constant in up:eq:17 is exactly one. -/
theorem speed (hv : 0 < v) (h : Cone A.correlation v) :
    |A.drift| ≤ v * A.correlation.χ := by
  have hb := le_of_tendsto_of_tendsto (dynamic A hv h).abs (equilibrium A.correlation)
    ((eventually_gt_atTop 0).mono fun N hN => test A.dynamics hN (-N) (N/v))
  rwa [abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm] at hb

end SquareWave

end Kpz.ThermalHierarchy
