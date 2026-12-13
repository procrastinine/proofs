module

public import Squeezing.FieldGroundFaint
public import Squeezing.FieldGroundHighLocal

@[expose] public section

/-!
# The field scale when no contrast floor is imposed

In any positive field the mean spin lies along X by charge conservation
and axial control. An uncertainty estimate can therefore cancel the
mean exactly. Together with the high-field obstruction this bounds
the applied field from above in terms of the readout cost alone.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture
open scoped InnerProductSpace

variable {N k : ℕ} {H : Op N} {h e E a χ D J q A : ℝ} {ψ v : Space N}

theorem field_y_zero (hc : Commute H (jz N)) (g : Ground (field H (jx N) h) e ψ)
    (hh : 0 < h) : expval (jy N) ψ = 0 := by
  have ht : inner ℂ ψ (above (field H (jx N) h) e (jz N ψ)) = 0 := by
    have he := above_symmetric g.symmetric e ψ (jz N ψ)
    have hz := g.above_zero 1
    rw [one_smul] at hz
    change inner ℂ (above _ e ψ) (jz N ψ) = _ at he
    rw [hz,inner_zero_left] at he
    exact he.symm
  rw [charge_transition hc g,inner_smul_right,inner_smul_right] at ht
  rw [expval,(mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
    (Complex.ofReal_ne_zero.mpr hh.ne'))).resolve_left Complex.I_ne_zero,Complex.zero_re]

theorem AxialControl.cancel (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground (field H (jx N) h) e ψ) (hh : 0 < h) (hw : squeezeWitness ψ q) :
    N ≤ 4*q*(‖jy N ψ‖^2+‖jz N ψ‖^2) := by
  have hy := field_y_zero hc g hh
  have hz := (r.susceptibility g hh.le).zero_mean g (z_symmetric N)
  have hm := hw.1
  have hb := (readout_cost hw).2
  simp only [hy,hz,zero_pow (by decide : 2 ≠ 0),add_zero] at hm hb
  apply (mul_le_mul_iff_of_pos_right hm).mp
  linarith only [hb]

theorem AxialControl.charge_bound (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground (field H (jx N) h) e ψ) (hh : 0 < h) (hχ : 0 < χ)
    (hb : h ≤ A) : ‖jz N ψ‖^2 ≤ Real.sqrt (χ*A)*N := by
  have hA := hh.trans_le hb
  have he := (field_noise hc (spin_frequency N) (z_symmetric N) g
    (r.susceptibility g hh.le)).2.2
  have hM := (abs_le.mp (mean_magnitude ψ g.unit)).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left hM
    (show 0 ≤ χ*N*h by positivity),mul_le_mul_of_nonneg_left hb
    (show 0 ≤ χ*(N:ℝ)^2 by positivity),show 0 ≤ χ*A*(N:ℝ)^2 by positivity]

theorem AxialControl.readout_floor (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hb : h ≤ A) (hD : 0 ≤ D)
    (hχ : 0 < χ) (hd : ‖comm (jx N) (comm H (jx N))‖ ≤ D*N)
    (hw : squeezeWitness ψ q) :
    Real.sqrt (h/(h+1)) ≤ 4*(Real.sqrt (D+1)+Real.sqrt (χ*A))*q := by
  have hd' : expval (comm (jy N) (comm H (jy N))) ψ ≤ D*(1/N)*(N:ℝ)^2 := by
    rw [show D*(1/N)*(N:ℝ)^2 = D*N by field_simp]
    exact y_double_bound hc g.unit hd
  have ht := scaled_transverse g hc (by positivity) hh hD hd'
  have hv := r.charge_bound hc g hh hχ hb
  have hs : ratio N (1/N) h*(‖jy N ψ‖^2+‖jz N ψ‖^2) ≤
      (Real.sqrt (D+1)+Real.sqrt (χ*A))*N := by
    linarith only [ht,hv,mul_le_mul_of_nonneg_right
      (ratio_le_one N (by positivity : 0 ≤ 1/(N:ℝ)) hh) (sq_nonneg ‖jz N ψ‖)]
  have hq := (readout_cost hw).1
  rw [←show ratio N (1/N) h = Real.sqrt (h/(h+1)) by rw [ratio,one_div,inv_mul_cancel₀ hn.ne']]
  apply (mul_le_mul_iff_of_pos_right hn).mp
  linarith only [mul_le_mul_of_nonneg_right (r.cancel hc g hh hw)
    (ratio_pos N (by positivity : 0 ≤ 1/(N:ℝ)) hh).le,mul_le_mul_of_nonneg_left hs hq]

def floorConstant (k : ℕ) (J χ : ℝ) : ℝ :=
  2+4*(Real.sqrt (4*((k:ℝ)+1)*J+1)+Real.sqrt (χ*(2*High.constant k J)))

theorem floorConstant_pos (k : ℕ) (J χ : ℝ) : 0 < floorConstant k J χ := by
  unfold floorConstant
  positivity

theorem AxialControl.local_floor (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hχ : 0 < χ)
    (a : Interaction H k J) (hk : 1 ≤ k) (hw : squeezeWitness ψ q) :
    Real.sqrt (h/(h+1)) ≤ floorConstant k J χ*q := by
  have hq := (readout_cost hw).1
  have hj := a.positive
  unfold floorConstant
  rcases le_total h (2*High.constant k J) with hb|hb
  · have hx : Interaction (jx N) 1 1 := by
      rw [← show FieldRotation.spin (N:=N) 1 0 0 = jx N by
        apply ContinuousLinearMap.ext; intro x; simp [spin_components]]
      exact High.spin_interaction N (by norm_num)
    linarith only [r.readout_floor hc g hn hh hb (by positivity) hχ (hx.double a) hw,hq]
  have ht := High.local_readout a hk g hn hh hw
  have hu : Real.sqrt (h/(h+1)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hq' : 1 ≤ 2*q := by
    apply (mul_le_mul_iff_of_pos_left hh).mp
    linarith only [ht,hb]
  exact hu.trans (hq'.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hq))

def upperConstant (a D χ : ℝ) : ℝ :=
  faintCost (1/((8*a^2/(5*D))*(1/(2*χ)))) + Real.sqrt (χ/(4*(4/5*a)^3))

theorem upperConstant_pos (ha : 0 < a) (hχ : 0 < χ) (D : ℝ) : 0 < upperConstant a D χ := by
  unfold upperConstant faintCost
  positivity

theorem AxialControl.ordered_readout (r : AxialControl H χ) (hc : Commute H (jz N))
    (g₀ : Ground H E v) (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (ha : 0 < a) (hχ : 0 < χ) (hD : 0 < D)
    (hd : ‖comm (jx N) (comm H (jx N))‖ ≤ D*N)
    (ho : a*(N:ℝ)^2 ≤ ‖jx N v‖^2) :
    squeezeWitness ψ (upperConstant a D χ * (1/N+Real.sqrt h)) := by
  unfold upperConstant
  let F := faintCost (1/((8*a^2/(5*D))*(1/(2*χ))))
  let R := Real.sqrt (χ/(4*(4/5*a)^3))
  have hf : 0 ≤ F := by unfold F faintCost; positivity
  have hr : 0 ≤ R := by unfold R; positivity
  change squeezeWitness ψ ((F+R)*(1/N+Real.sqrt h))
  rcases le_total (2*a*h*(N:ℝ)^2) D with hs|hs
  · have hw := ((r.stiff hc g₀ hχ hn).faint_ordered g₀ (by positivity) hc g hn hh ha hD hd ho hs).2.2
    refine readout_mono hw ?_
    change F/N ≤ _
    rw [div_eq_mul_one_div]
    gcongr
    · exact le_add_of_nonneg_right hr
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hx := contrast_amplitude hc hn g₀ g hh hd ho zero_lt_one le_rfl (by simpa using! hs)
  rw [mul_one] at hx
  refine readout_mono (r.readout hc g hn hh (by positivity) hx) ?_
  rw [show χ*h/(4*(4/5*a)^3) = χ/(4*(4/5*a)^3)*h by ring,Real.sqrt_mul (by positivity)]
  change R * Real.sqrt h ≤ _
  exact mul_le_mul (le_add_of_nonneg_left hf) (le_add_of_nonneg_left (by positivity))
    (Real.sqrt_nonneg _) (add_nonneg hf hr)

/-- A small cost at fixed field forces magnetization. In particular a
cost of order p at a field of order p squared forces positive contrast. -/
theorem AxialControl.inverse (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hb : h ≤ A) (hχ : 0 < χ)
    (hd : ‖comm (jx N) (comm H (jx N))‖ ≤ D*N)
    (hw : squeezeWitness ψ q) :
    h*N ≤ 8*q^2*(D+A/2+χ*A^2)*expval (jx N) ψ := by
  let M := expval (jx N) ψ
  let Y := ‖jy N ψ‖^2
  let Z := ‖jz N ψ‖^2
  have hM := (spin_sign hc).mean_nonneg g hh
  have hy : 4*h*Y^2 ≤ M*(D*N+A*(N:ℝ)/2) := by
    unfold Y M
    rw [←pow_mul]
    refine (conjugate_moment hc g hh).trans (mul_le_mul_of_nonneg_left ?_ hM)
    linarith only [y_double_bound hc g.unit hd,mul_le_mul_of_nonneg_right hb hn.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (mean_magnitude ψ g.unit)).2 hh.le]
  have hz : 4*h*Z^2 ≤ χ*N*A^2*M := by
    have he := (field_noise hc (spin_frequency N) (z_symmetric N) g
      (r.susceptibility g hh.le)).2.2
    unfold Z M
    linarith only [mul_le_mul_of_nonneg_left he hh.le,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le hb 2) (show 0 ≤ χ*N*expval (jx N) ψ by positivity)]
  have hu := pow_le_pow_left₀ hn.le (r.cancel hc g hh hw) 2
  have ht : (N:ℝ)^2 ≤ 32*q^2*(Y^2+Z^2) := by
    change (N:ℝ)^2 ≤ (4*q*(Y+Z))^2 at hu
    linarith only [hu,mul_nonneg (sq_nonneg q) (sq_nonneg (Y-Z))]
  apply (mul_le_mul_iff_of_pos_right hn).mp
  change h*N*N ≤ 8*q^2*(D+A/2+χ*A^2)*M*N
  linarith only [mul_le_mul_of_nonneg_left ht hh.le,mul_le_mul_of_nonneg_left hy
    (sq_nonneg q),mul_le_mul_of_nonneg_left hz (sq_nonneg q)]

end Squeezing.FieldGround
