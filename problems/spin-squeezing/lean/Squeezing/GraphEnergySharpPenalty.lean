module

public import Squeezing.GraphEnergySharpKraus

@[expose] public section

/-!
# Quadratic penalties on the measurement outcomes

A discrete Gaussian penalty bounds the entropy of a finite record uniformly
in the number of outcomes. Its center can be chosen after the input state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {l : ℝ}

def price (l : ℝ) := 2 + Real.log 4 - Real.log l

theorem geometric (s : Finset ℤ) (m : ℤ) {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    ∑ n ∈ s, r^(n-m).natAbs ≤ 2*(1-r)⁻¹ := by
  have bound (t : Finset ℤ) (ht : Set.InjOn (fun n => (n-m).natAbs) ↑t) :
      ∑ n ∈ t, r^(n-m).natAbs ≤ (1-r)⁻¹ := by
    rw [←tsum_geometric_of_lt_one hr hu,
      ←Finset.sum_image (f:=fun a : ℕ => r^a) ht]
    exact (summable_geometric_of_lt_one hr hu).sum_le_tsum _ (fun _ _ => by positivity)
  rw [←Finset.sum_filter_add_sum_filter_not s (fun n => m ≤ n),two_mul]
  apply add_le_add (bound _ ?_) (bound _ ?_) <;>
    intro a ha b hb he <;> simp only [Finset.mem_coe,Finset.mem_filter] at ha hb <;>
    simp only at he <;> omega

theorem geometric_cost (hl : 0 < l) (hu : l ≤ 1) :
    2*(1-Real.exp (-l))⁻¹ ≤ 4/l := by
  have ht : Real.exp (-l) ≤ 1/(1+l) := by
    rw [Real.exp_neg,one_div]
    exact (inv_anti₀ (by positivity : 0 < 1+l) (by linarith only [Real.add_one_le_exp l]))
  have hx := (le_div_iff₀ (by positivity : 0 < 1+l)).mp ht
  have hh : 0 < 1 - Real.exp (-l) := by
    rw [sub_pos,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hl
  rw [←div_eq_mul_inv,div_le_div_iff₀ hh hl]
  nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hu) hh.le]

theorem outcome_cost (s : Finset ℤ) (q a : ℝ) (hl : 0 < l) (hu : l ≤ 1) :
    ∑ n ∈ s, Real.exp (q - l*((n:ℝ)-a)^2) ≤ Real.exp (q + price l) := by
  have hh (n : ℤ) : Real.exp (q-l*((n:ℝ)-a)^2) ≤
      Real.exp (q+2) * (Real.exp (-l))^(n-⌊a⌋).natAbs := by
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    have hd : ((n-⌊a⌋).natAbs:ℝ) = |(n:ℝ) - (⌊a⌋:ℝ)| := by
      have he := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs (n-⌊a⌋))
      simpa only [Int.cast_natCast,Int.cast_abs,Int.cast_sub] using he
    have ht : |(n:ℝ) - (⌊a⌋:ℝ)| ≤ ((n:ℝ)-a)^2 + 2 := by
      exact abs_le.mpr ⟨by linarith only [Int.floor_le a,sq_nonneg ((n:ℝ)-a+1/2)],
        by linarith only [Int.lt_floor_add_one a,sq_nonneg ((n:ℝ)-a-1/2)]⟩
    rw [hd]
    linarith only [mul_le_mul_of_nonneg_left ht hl.le,hu]
  refine (Finset.sum_le_sum fun n _ => hh n).trans ?_
  rw [←Finset.mul_sum,price,show q+(2+Real.log 4-Real.log l) =
    (q+2)+(Real.log 4-Real.log l) by ring,Real.exp_add (q+2),Real.exp_sub,
    Real.exp_log hl,Real.exp_log (by norm_num : (0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (geometric s ⌊a⌋ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).trans (geometric_cost hl hu)

def penalty (N : ℕ) (a : ℝ) (n : ℤ) : Op N := ((((n:ℝ)-a)^2:ℝ):ℂ) • (1:Op N)

theorem Measurement.penalized {s : Finset ℤ} {P T : s → Op N} (h : Measurement P)
    (ht : ∀ i, (T i).toLinearMap.IsSymmetric) {q : ℝ} (hc : ∀ i, Capped (T i) q)
    (hl : 0 < l) (hu : l ≤ 1) (a : ℝ) :
    Capped (compress P T - (l:ℂ) • compress P (fun n => penalty N a n)) (q + price l) := by
  rw [←compress_scale,←compress_sub]
  refine h.capped (q:=fun n => q-l*((n.val:ℝ)-a)^2) ?_ ?_ ?_
  · intro i
    exact (ht i).sub (scalar_symmetric (scalar_symmetric (self_one _) _) _)
  · intro i σ d
    rw [mean_sub,mean_scale,penalty,mean_scale,mean_one d.trace]
    linarith only [hc i σ d]
  exact (Finset.sum_subtype s (fun _ => Iff.rfl)
    (fun n => Real.exp (q-l*((n:ℝ)-a)^2))).symm.le.trans (outcome_cost s q a hl hu)

end Squeezing.GraphEnergy.Sharp
