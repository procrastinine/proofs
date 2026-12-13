module

public import Squeezing.MixedOptimalTangent
public import Squeezing.MixedNoiseObstruction

@[expose] public section

/-!
# A sharp all-time lower bound for one-axis twisting

The transverse determinant bound and a tangent inequality give a
lower bound for every twisting angle and every unit detector. The
leading constant agrees with the constructive cubic-time readout.
The argument applies to every mixture with pairwise independent
polarization signs of common positive mean.
-/

noncomputable section
namespace Squeezing.Mixed.Optimal

open ChainOperators Exchange Conjecture CubicTime OAT Filter
open scoped Topology

variable {n : ℕ} {p x u v q : ℝ} {w : Config (n+2) → ℝ}

theorem contrast_bound (n : ℕ) (x : ℝ) :
    (Real.cos x^(n+1))^2 ≤ 1 := by
  have h := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x) (n:=n+1)
  rw [←abs_pow] at h
  simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) h (n:=2)

theorem floor_nonnegative (hp : 0 < p) (n : ℕ) : 0 ≤ floor n p := by
  have hs := scale_positive n
  have hm := minimum_pos hp
  have hw := weight_nonnegative n
  unfold floor
  positivity

theorem trace_determinant (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1) (x : ℝ) :
    weight n * minimum p * polarization n p x ^ 2 * (2+excess n p x) ≤
      (scale n^2+2*minimum p*p^2) * determinant n p x := by
  have hw := weight_nonnegative n
  have hm := minimum_pos hp
  have hp₂ := pow_le_one₀ hp.le hp' (n:=2)
  have hd := MixedNoise.pure_floor n hp₂ x
  have hd' := (sq_nonneg _).trans hd
  have hf : weight n*minimum p*polarization n p x^2 ≤
      minimum p*p^2*determinant n p x := by
    rw [polarization,mul_pow]
    linear_combination minimum p*p^2*((Real.cos x^(n+1))^2)*weight_le n +
      minimum p*p^2*hd
  have hg : weight n*minimum p*polarization n p x^2 ≤ minimum p*p^2 := by
    rw [polarization,mul_pow]
    linear_combination minimum p*p^2*((Real.cos x^(n+1))^2)*weight_le n +
      minimum p*p^2*contrast_bound n x
  have hb : weight n*minimum p*polarization n p x^2*shear n p x^2 ≤
      scale n^2*determinant n p x := by
    rw [polarization,mul_pow]
    linear_combination (Real.cos x^(n+1))^2*shear_tangent hp n x +
      scale n^2*determinant_lower n hp₂ x
  rw [show 2+excess n p x = 1+shear n p x^2+determinant n p x by
    unfold determinant
    ring]
  linear_combination hf + hb + determinant n p x*hg

theorem axis (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1) (x : ℝ) (he : u^2+v^2=1) :
    floor n p * polarization n p x^2 ≤
      (1+excess n p x)*u^2 + 2*shear n p x*u*v + v^2 := by
  have hs := scale_positive n
  have hm := minimum_pos hp
  have hv := excess_nonnegative n p x
  have hf : determinant n p x ≤
      (2+excess n p x)*((1+excess n p x)*u^2 + 2*shear n p x*u*v + v^2) := by
    rw [determinant,show 2+excess n p x = 1+(1+excess n p x) by ring]
    exact MixedNoise.determinant_inequality he
  rw [floor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 2+excess n p x by positivity)
  linear_combination trace_determinant n hp hp' x + (scale n^2+2*minimum p*p^2)*hf

theorem witness_floor (h : Signs w p) (hp : 0 < p) (hp' : p ≤ 1)
    (hw : Witness (mixture w x) q) : floor n p ≤ q := by
  simp only [Witness,h.mean_x,mean_y,mean_z,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hw
  obtain ⟨hM,a,u,v,hunit,ho,hq⟩ := hw
  have ha := (mul_eq_zero.mp ho).resolve_right (sq_pos_iff.mp hM)
  subst a
  have he : u^2+v^2=1 := by simpa only [zero_pow (by decide : 2 ≠ 0),zero_add] using hunit
  rw [SpinLimit.zero_axis,h.covariance,show ((n+2:ℕ):ℝ) = particles n by simp [particles]] at hq
  apply le_of_mul_le_mul_right _ hM
  linear_combination (particles n^2/4)*axis n hp hp' x he + hq

theorem all_time (hp : 0 < p) (hp' : p ≤ 1)
    (hw : Witness (state (n+2) p x) q) : floor n p ≤ q :=
  witness_floor (signs _ hp.le hp') hp hp' hw

theorem sharp_lower (hp : 0 < p) (hp' : p ≤ 1) {c : ℝ} (hc : c < minimum p) :
    ∀ᶠ n in atTop, ∀ x q : ℝ, Witness (state (n+2) p x) q →
      c < particles n^(2/3:ℝ)*q := by
  filter_upwards [(floor_limit hp).eventually (eventually_gt_nhds hc)] with n hn x q hq
  rw [←scale_square]
  exact hn.trans_le (mul_le_mul_of_nonneg_left (all_time hp hp' hq) (sq_nonneg _))

theorem sharp_upper (hp : 0 < p) (hp' : p ≤ 1) :
    Tendsto (fun n => particles n^(2/3:ℝ)*cost (state (n+2) p (twistAngle (angle p) n)))
      atTop (𝓝 (minimum p)) := sharp hp hp' (angle_pos hp)

end Squeezing.Mixed.Optimal
