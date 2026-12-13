module

public import Squeezing.GraphSpinAngleFamily
public import Squeezing.GraphCostReadout

@[expose] public section

/-!
# A bound on lost polarization before the measurement
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

variable {p : Parameters} {a C : ℝ} {n : ℕ → ℕ} {K : ∀ k, Op (n k + 2)}
    {x z : ∀ k, GraphEnergy.Mat (n k + 2)} {t : ℕ → ℝ}

/-- A bound on the contrast error controls the loss of spin up to the
measurement time. -/
theorem prior_loss {m : ℕ} {A : Op (m+2)} {t : ℝ} (ha : a ≠ 0)
    (ht : t ∈ Set.Icc 0 (2/|a| * scale m))
    (hx : |magnetization (quench A t) - magnetization (quench (ideal (m+2) a) t)| ≤
      4*scale m^2/particles m) :
    particles m/2 - 27*particles m^(2/3:ℝ)/2 ≤
      expval (jx (m+2)) (Protection.schrodinger A t (plusX (m+2))) := by
  have hs : |a*t/2| ≤ scale m := by
    rw [abs_div,abs_mul,abs_of_nonneg ht.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2
      (abs_nonneg _)) (by norm_num : 0 ≤ (2:ℝ))).trans_eq ?_
    field_simp
  have hv := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hv
  rw [ideal_quench,(state_moments _ _).1,magnetization_eq,
    show ((m+2:ℕ):ℝ) = particles m by rw [particles]; push_cast; rfl] at hx
  have hm := size_pos m
  have h₁ : 1 - 2/particles m * expval (jx (m+2))
      (Protection.schrodinger A t (plusX (m+2))) ≤ 27*scale m^2/particles m := by
    have hz := div_le_div_of_nonneg_right hv hm.le
    have hp : 0 ≤ scale m^2/particles m := by positivity
    linear_combination polarization_loss m (a*t/2) + (abs_le.mp hx).1 + hz/2 + 45/2 * hp
  rw [←Mixed.scale_square]
  field_simp at h₁
  linarith only [h₁]

variable (h : Graphs p K x z)
include h

theorem prior (hE : Critical n (errors x z))
    (hr : Tendsto (fun k => budget x z k/scale (n k)^2) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 (2/|a| * scale (n k)),
      |magnetization (quench (family K p.J a x z k) t) -
        magnetization (quench (ideal (n k+2) a) t)| ≤ 4*scale (n k)^2/particles (n k) := by
  obtain ⟨c,hc,hb⟩ := accuracy (a:=a) h (hE.small h.size)
  have hl := hr.const_mul c
  rw [mul_zero] at hl
  filter_upwards [hb,hl.eventually_lt_const zero_lt_one,
    (hE.const_mul (c*(2/|a|))).bound h.size] with k hk hl' hh t ht
  have hs := Mixed.scale_positive (n k)
  have hn := size_pos (n k)
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hl'
  have he : 0 ≤ errors x z k := Sparse.error_nonneg _ (GraphEnergy.cost_pos _ _ _).le
  have he' : c * (budget x z k + t * errors x z k) ≤ 2*scale (n k)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 he) hc.le
    have h₂ := mul_le_mul_of_nonneg_right hh hs.le
    linear_combination hl'.le + h₁ + h₂
  apply (contrast_distance _ _ _).trans
  rw [show ((n k+2:ℕ):ℝ) = particles (n k) by rw [particles]; push_cast; rfl]
  exact (mul_le_mul_of_nonneg_left ((hk.xBound t ht.1).trans he')
    (by positivity : (0:ℝ) ≤ 2/particles (n k))).trans_eq (by ring)

/-- The conclusion also applies to a Hamiltonian differing from the
model by a scalar, since all readouts use the evolved density operator. -/
theorem cubic (ha : a ≠ 0) (hE : Critical n (errors x z))
    (hr : Tendsto (fun k => budget x z k/scale (n k)^2) atTop (𝓝 0))
    {A : ∀ k, Op (n k+2)} (hA : ∀ k, (A k).toLinearMap.IsSymmetric)
    (he : (fun k => quench (family K p.J a x z k)) = (fun k => quench (A k))) :
    cubicReadout (GraphCost.sample h.size hA) := by
  have hb : 0 < 2/|a| := by positivity
  obtain ⟨R,hs,hR⟩ := critical_protocol h ha hE
  have hp := prior (a:=a) h hE hr
  rw [he] at hs
  obtain ⟨D,hD,hq⟩ := hs.power hR hb
  refine ⟨fun k => 2/|a| * scale (n k),2/|a|,D,hb,hD,?_⟩
  filter_upwards [hq,hp] with k hk hl
  dsimp only [GraphCost.sample]
  rw [show ((n k+2:ℕ):ℝ) = particles (n k) by rw [particles]; push_cast; rfl]
  refine ⟨(mul_pos hb (Mixed.scale_positive _)).le,le_rfl,hk,fun t ht => prior_loss ha ht ?_⟩
  have hh := hl t ht
  rw [show quench (family K p.J a x z k) = quench (A k) from congrFun he k] at hh
  exact hh

end Squeezing.GraphSpin.Angle
