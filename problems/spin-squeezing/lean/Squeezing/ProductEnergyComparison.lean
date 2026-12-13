module

public import Squeezing.ProductEnergyIntegrated
public import Squeezing.ProductEnergyMoments

@[expose] public section

/-!
# A root mean square bound from a reference exponential moment

A spectral projection of the positive square root of the Gram
operator converts an operator tail into a finite probability.
At threshold $t$ we split the likelihood at $s t$. The reference
decay then has rate $(\lambda-s)/2$ after squaring the event bound.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert Mixed Ward GraphEnergy.Thermal
open Velocity MeasureTheory

variable {N : ℕ} {η ρ A B R T : Op N} {l M s : ℝ}
  {ι : Type*} [Fintype ι] {p x : ι → ℝ}

def offset (l s M : ℝ) := Real.sqrt 8 * Real.sqrt (Real.sqrt M)/(l-s)

theorem offset_nonneg (h : s < l) (M : ℝ) : 0 ≤ offset l s M :=
  div_nonneg (by positivity) (sub_nonneg.mpr h.le)

namespace Moment

def test (b : OrthonormalBasis ι ℂ (Space N)) (x : ι → ℝ) (t : ℝ) :=
  spectral b (fun i => if t < x i then 1 else 0)

theorem projection (b : OrthonormalBasis ι ℂ (Space N)) (x : ι → ℝ) (t : ℝ) :
    Projection (test b x t) := by
  unfold test
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact fun v w => (spectral_move _ _ v w).symm
  apply on_basis b
  intro i
  rw [mul_apply_eq_comp,spectral_level,map_smul,spectral_level]
  split <;> simp

theorem probability (b : OrthonormalBasis ι ℂ (Space N)) (x : ι → ℝ) (t : ℝ) :
    mean ρ (test b x t) = Moment.tail (fun i => expval ρ (b i)) x t := by
  rw [test,Density.mean_eigen b (spectral_level _ _),Moment.tail]
  simp only [mul_ite,mul_zero,mul_one]

theorem markov (hp : ∀ i, 0 ≤ p i) (hl : 0 ≤ l)
    (hm : ∑ i, p i*Real.exp (l*x i) ≤ M) (t : ℝ) :
    Moment.tail p x t ≤ M * Real.exp (-(l*t)) := by
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),Moment.tail,Finset.sum_mul]
  apply le_trans _ hm
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · next hi =>
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hi.le hl)) (hp i)
  rw [zero_mul]
  exact mul_nonneg (hp i) (Real.exp_pos _).le

theorem decay_bound {q t : ℝ} (s : ℝ) (hM : 0 ≤ M) (h : q ≤ M*Real.exp (-(l*t))) :
    Real.exp (s*t/4) * Real.sqrt (Real.sqrt q) ≤
      Real.sqrt (decay (Real.sqrt M) ((l-s)/2) t) := by
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h))
    (Real.exp_pos _).le).trans
  rw [decay,Real.sqrt_mul hM,Real.sqrt_mul (Real.sqrt_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _),←Real.exp_half,←Real.exp_half,←Real.exp_half,
    mul_left_comm,←Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem offset_integral (h : s < l) (M : ℝ) :
    ∫ t, weighted (decay (Real.sqrt M) ((l-s)/2)) t ∂positiveLine = offset l s M^2 := by
  rw [decay_integral _ (half_pos (sub_pos.mpr h)),offset,div_pow,div_pow,mul_pow,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  have hu := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem tail_projected (a : Frame η A) (c : Frame ρ B)
    (b : OrthonormalBasis ι ℂ (Space N)) (x : ι → ℝ) (hs : 0 < s) (hl : s < l)
    (hm : ∑ i, expval ρ (b i)*Real.exp (l*x i) ≤ M) (t : ℝ) :
    Real.sqrt (Moment.tail (fun i => expval η (b i)) x t) ≤
      Real.sqrt (Moment.tail (a.mass c) (fun z => a.logRatio c z / s) t) +
      Real.sqrt (decay (Real.sqrt M) ((l-s)/2) t) := by
  have h := a.event c (projection b x t) (s*t)
  rw [probability,probability] at h
  have hM := le_trans (Finset.sum_nonneg (s:=Finset.univ) (fun i _ =>
    mul_nonneg (c.density.nonneg (b i)) (Real.exp_pos (l*x i)).le)) hm
  apply h.trans
  apply add_le_add
  · simp only [Frame.tail,Moment.tail,lt_div_iff₀ hs,mul_comm t s]
    exact le_rfl
  exact decay_bound s hM (markov (fun i => c.density.nonneg _) (hs.trans hl).le hm t)

end Moment

namespace Frame

open Moment

variable (a : Frame η A) (b : Frame ρ B)

theorem log_integral (s : ℝ) :
    ∫ t, weighted (Moment.tail (a.mass b) (fun z => a.logRatio b z / s)) t ∂positiveLine ≤
      (D₂ η A B / s)^2 := by
  apply (tail_bound (a.mass_nonneg b) _).trans
  rw [div_pow,a.second b,Finset.sum_div]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [div_pow,mul_div_assoc])

include a b in
theorem moment (hs : 0 < s) (hl : s < l) (hm : Exponential ρ T l M) :
    rms η T ≤ D₂ η A B / s + offset l s M := by
  obtain ⟨R,hR,he,h⟩ := hm
  obtain ⟨v,x,hv,hx⟩ := positive_basis hR
  have h₁ (i) : NormedSpace.exp ((l:ℂ) • R) (v i) = (Real.exp (l*x i):ℂ) • v i :=
    expo_level (hv i) l
  rw [Density.mean_eigen v h₁] at h
  have h₂ (i) : (R^2) (v i) = ((x i^2:ℝ):ℂ) • v i := power_eigen (hv i) 2
  have hu := integrated
    (tail_integrable (fun i => expval η (v i)) x)
    (tail_integrable (a.mass b) (fun z => a.logRatio b z / s))
    (decay_integrable (Real.sqrt M) (half_pos (sub_pos.mpr hl)))
    (fun t _ => ⟨Moment.tail_nonneg (fun i => a.density.nonneg _) _ _,
      Moment.tail_nonneg (a.mass_nonneg b) _ _,mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le⟩)
    (fun t _ => tail_projected a b v x hs hl h t)
    (div_nonneg (show 0 ≤ D₂ η A B from prepared_nonneg) hs.le)
    (offset_nonneg hl M) (a.log_integral b s) (offset_integral hl M).le
  rw [tail_exact _ hx,←Density.mean_eigen v h₂,he] at hu
  exact hu

end Frame

end Squeezing.ProductEnergy
