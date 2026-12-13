module

public import Squeezing.FieldGroundLadder

@[expose] public section

/-!
# Ground energy cost of adding the charge penalty

The bound on the axial second moment gives a one-sided difference
estimate in the penalty strength. Summing on the geometric sequence
a, a/4, a/16, … controls the full cost, including when energy levels cross.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque Filter
open scoped InnerProductSpace Topology

variable {N : ℕ} {K : Op N} {a h E e : ℝ} {ψ v : Space N}

theorem quadratic_ground (hk : Rotational K) (a h : ℝ) :
    ∃ e ψ, Ground (field (system K a) (jx N) h) e ψ := by
  apply ground_exists
  exact (hermitian hk a).sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal h) (x_symmetric N))

theorem base_ground (hk : Rotational K) (h : ℝ) :
    ∃ e ψ, Ground (field K (jx N) h) e ψ := by
  apply ground_exists
  exact hk.symmetric.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal h) (x_symmetric N))

theorem ratio_product (N : ℕ) (ha : 0 ≤ a) (hh : 0 < h) :
    a*N*ratio N a h ≤ Real.sqrt (a*h*N) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  have ht := mul_le_mul_of_nonneg_left
    (show a*N*ratio N a h^2 ≤ h by
      linarith only [ratio_sq N ha hh, mul_nonneg hh.le (sq_nonneg (ratio N a h))])
    (show 0 ≤ a*N by positivity)
  linarith only [ht]

theorem quarter_root (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x/4) = Real.sqrt x / 2 := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hx]
  ring

private theorem quarter_step (hk : Rotational K) (ha : 0 ≤ a) (hh : 0 < h)
    (g : Ground (field (system K a) (jx N) h) e ψ)
    (g' : Ground (field (system K (a/4)) (jx N) h) E v) :
    e-E ≤ 3/4 * Real.sqrt (a*h*N) + 9/16*a := by
  have ha' : 0 ≤ a/4 := by positivity
  have ht := g.minimum v
  have hg := g'.mean
  rw [g'.unit, one_pow, mul_one, field_form, system_energy] at ht
  rw [field_form, system_energy] at hg
  have hq := mul_le_mul_of_nonneg_left (axial_crossover hk g' ha' hh) ha
  have hs := ratio_product N ha' hh
  rw [show a/4*h*N = a*h*N/4 by ring, quarter_root _ (by positivity)] at hs
  linarith only [ht,hg,hq,hs]

private theorem energy_partial (hk : Rotational K) (hh : 0 < h)
    (g₀ : Ground (field K (jx N) h) E v) (n : ℕ) {a e : ℝ} {ψ : Space N}
    (ha : 0 ≤ a) (g : Ground (field (system K a) (jx N) h) e ψ) :
    e-E ≤ 3/2*Real.sqrt (a*h*N) + 3/4*a + (1/4:ℝ)^n*a*‖jz N v‖^2 := by
  induction n generalizing a e ψ with
  | zero =>
    have ht := g.minimum v
    have hg := g₀.mean
    rw [g₀.unit,one_pow,mul_one,field_form,system_energy] at ht
    rw [field_form] at hg
    rw [pow_zero]
    linarith only [ht,hg,ha,Real.sqrt_nonneg (a*h*N)]
  | succ n ih =>
    obtain ⟨e',w,g'⟩ := quadratic_ground hk (a/4) h
    have hs := ih (by positivity : 0 ≤ a/4) g'
    rw [show a/4*h*N = a*h*N/4 by ring, quarter_root _ (by positivity)] at hs
    rw [pow_succ]
    linarith only [quarter_step hk ha hh g g',hs]

theorem penalty_cost (hk : Rotational K) (ha : 0 ≤ a) (hh : 0 < h)
    (g₀ : Ground (field K (jx N) h) E v)
    (g : Ground (field (system K a) (jx N) h) e ψ) :
    e-E ≤ 3/2*Real.sqrt (a*h*N) + 3/4*a := by
  let c := 3/2*Real.sqrt (a*h*N) + 3/4*a
  have hl : Tendsto (fun n : ℕ => c + (1/4:ℝ)^n*a*‖jz N v‖^2) atTop (𝓝 c) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ)/4 < 1)
    simpa using! (((ht.mul_const a).mul_const (‖jz N v‖^2)).const_add c)
  exact ge_of_tendsto hl (Eventually.of_forall fun n => energy_partial hk hh g₀ n ha g)

end Squeezing.FieldGround
