module

public import Squeezing.FieldGroundAligned
public import Squeezing.WardThird

@[expose] public section

/-!
# A high-field lower bound without a gap estimate

The transverse field contributes h times the magnetization to the
double commutator of any perpendicular spin. Its contribution to the
third moment has the same form with h cubed. Those leading terms fix
the limiting lower bound at the coherent-state cost.
-/

noncomputable section
namespace Squeezing.FieldGround.High
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture FieldRotation
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {e h q K D L u v w : ℝ} {ψ : Space N}

def bare (N : ℕ) (h : ℝ) : Op N := (-(h:ℂ)) • jx N

theorem split (H : Op N) (h : ℝ) : field H (jx N) h = H + bare N h := by
  apply ContinuousLinearMap.ext
  intro z
  simp [bare,field,sub_eq_add_neg]

theorem comm_smul (A B : Op N) (c : ℂ) : comm A (c • B) = c • comm A B := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [TowerIdentity.comm,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,map_smul,smul_sub]

theorem act (N : ℕ) (h u v w : ℝ) :
    comm (bare N h) (spin u v w) = (-(h:ℂ)*Complex.I) • spin 0 (-w) v := by
  have hx : spin (N:=N) 1 0 0 = jx N := by
    apply ContinuousLinearMap.ext
    intro z
    simp [spin_components]
  have ht := spin_bracket N 1 0 0 u v w
  simp only [hx,zero_mul,sub_zero,one_mul,zero_sub] at ht
  apply ContinuousLinearMap.ext
  intro z
  change (-(h:ℂ)) • jx N (spin u v w z) - spin u v w ((-(h:ℂ)) • jx N z) = _
  rw [map_smul,←smul_sub]
  change comm (jx N) (spin u v w) = _ at ht
  change (-(h:ℂ)) • (comm (jx N) (spin u v w) z) = _
  rw [ht,smul_apply,smul_apply,smul_smul]

theorem signal (hu : u^2+v^2+w^2=1)
    (hp : u*expval (jx N) ψ + v*expval (jy N) ψ + w*expval (jz N) ψ = 0) (h : ℝ) :
    expval (comm (spin u v w) (comm (bare N h) (spin u v w))) ψ =
      h*expval (jx N) ψ := by
  have ht := spin_bracket N u v w 0 (-w) v
  simp only [mul_zero,sub_zero,one_mul,zero_sub] at ht
  have he : comm (spin u v w) (comm (bare N h) (spin u v w)) =
      (h:ℂ) • spin (v*v-w*(-w)) (-(u*v)) (u*(-w)) := by
    change comm (spin (N:=N) u v w) (spin 0 (-w) v) = _ at ht
    rw [act,comm_smul,ht,smul_smul,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg]
  rw [he,expval,smul_apply,inner_smul_right,Complex.re_ofReal_mul]
  change h * expval (spin _ _ _) ψ = _
  rw [spin_mean]
  linear_combination h*expval (jx N) ψ*hu - h*u*hp

theorem triple (N : ℕ) (h u v w : ℝ) :
    comm (bare N h) (comm (bare N h) (comm (bare N h) (spin u v w))) =
      ((h^2:ℝ):ℂ) • comm (bare N h) (spin u v w) := by
  have hn : spin (N:=N) 0 (- -w) (-v) = (-1:ℂ) • spin 0 (-w) v := by
    apply ContinuousLinearMap.ext
    intro z
    simp [spin_components]
  rw [act,comm_smul,act,comm_smul,comm_smul,act,hn]
  simp only [smul_smul,Complex.ofReal_pow]
  congr 1
  linear_combination ((h:ℂ)^3*Complex.I)*Complex.I_mul_I

theorem third_signal (hu : u^2+v^2+w^2=1)
    (hp : u*expval (jx N) ψ + v*expval (jy N) ψ + w*expval (jz N) ψ = 0) (h : ℝ) :
    expval (third (bare N h) (spin u v w)) ψ = h^3*expval (jx N) ψ := by
  have he : third (bare N h) (spin u v w) =
      ((h^2:ℝ):ℂ) • comm (spin u v w) (comm (bare N h) (spin u v w)) := by
    rw [third,triple,comm_smul]
  rw [he,expval,smul_apply,inner_smul_right,Complex.re_ofReal_mul]
  change h^2*expval (comm _ _) ψ = _
  rw [signal hu hp]
  ring

theorem mean_sq (hg : ‖ψ‖=1) :
    (expval (jx N) ψ)^2+(expval (jy N) ψ)^2+(expval (jz N) ψ)^2 ≤ ((N:ℝ)/2)^2 := by
  let x := expval (jx N) ψ
  let y := expval (jy N) ψ
  let z := expval (jz N) ψ
  let R := x^2+y^2+z^2
  have ht := (pow_le_pow_left₀ (abs_nonneg _)
    (mean_le_norm (spin x y z) hg) 2).trans (spin_norm x y z ψ hg)
  rw [sq_abs,spin_mean] at ht
  change (x*x+y*y+z*z)^2 ≤ ((N:ℝ)/2)^2*R at ht
  rw [←sq,←sq,←sq,sq (x^2+y^2+z^2)] at ht
  change R ≤ _
  rcases lt_or_ge 0 R with hr|hr
  · exact (mul_le_mul_iff_of_pos_right hr).mp ht
  exact hr.trans (sq_nonneg _)

theorem magnetization (g : Ground (field H (jx N) h) e ψ) (hK : ‖H‖ ≤ K*N) :
    h*((N:ℝ)/2)-2*K*N ≤ h*expval (jx N) ψ := by
  have ht := g.minimum (plusX N)
  rw [plusX_norm,one_pow,mul_one,field_form,aligned_mean] at ht
  have he := g.mean
  rw [field_form] at he
  linarith only [ht,he,(abs_le.mp ((abs_expval_le H _ (plusX_norm N)).trans hK)).2,
    (abs_le.mp ((abs_expval_le H _ g.unit).trans hK)).1]

theorem cost {n T V W C : ℝ} (hn : 0 < n) (hh : 0 < h)
    (hc : 0 ≤ C) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hT : 0 ≤ T) (hV : 0 ≤ V)
    (ht : h*(n/2)-C*n ≤ T) (hw : W ≤ n/2*h^3+L*n*h^2) (hv : V ≤ q*n/4)
    (hi : T^3 ≤ 4*V^2*W) :
    h ≤ 6*C+2*L+h*q := by
  rcases le_total 1 q with hr|hr
  · linarith only [hc,hL,le_mul_of_one_le_right hh.le hr]
  have hu : T^3 ≤ 4*(q*n/4)^2*(n/2*h^3+L*n*h^2) := by
    refine (hi.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hv 2) (by positivity)) (by positivity)
  have ht' : h^3*n^3-6*C*h^2*n^3 ≤ 8*T^3 := by
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ h^2*n^2 by positivity),
      show 0 ≤ (2*T-h*n)^2*(2*T+2*h*n) by positivity]
  have hq₁ : q^2 ≤ q := by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hr hq
  apply (mul_le_mul_iff_of_pos_left (show 0 < h^2*n^3 by positivity)).mp
  linarith only [hu,ht',mul_le_mul_of_nonneg_left hq₁ (show 0 ≤ h^3*n^3 by positivity),
    mul_le_mul_of_nonneg_left (hq₁.trans hr) (show 0 ≤ L*h^2*n^3 by positivity)]

/-- An abstract high-field test. The third commutator is compared with
the field-only value, leaving at most two factors of h. -/
theorem readout (g : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ)) (hh : 0 < h)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hH : ‖H‖ ≤ K*N)
    (hd : ∀ u v w : ℝ, u^2+v^2+w^2=1 →
      ‖comm (spin u v w) (comm H (spin u v w))‖ ≤ D*N)
    (ht : ∀ u v w : ℝ, u^2+v^2+w^2=1 →
      ‖third (field H (jx N) h) (spin u v w)-third (bare N h) (spin u v w)‖ ≤ L*N*h^2)
    (hw : squeezeWitness ψ q) :
    h ≤ 6*(2*K+D)+2*L+h*q := by
  have hq := (readout_cost hw).1
  obtain ⟨_,u,v,w,hu,hp,hv⟩ := hw
  let G := field H (jx N) h
  let A := spin (N:=N) u v w
  let T := expval (comm A (comm G A)) ψ
  have hT : 0 ≤ T := by
    unfold T
    rw [double_commutator G A ψ e g.symmetric (spin_symmetric _ _ _ _) g.eigen]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (g.minimum _))
  have h₁ : h*((N:ℝ)/2)-(2*K+D)*N ≤ T := by
    have he : T = expval (comm A (comm H A)) ψ + h*expval (jx N) ψ := by
      rw [←signal hu hp h]
      have hs : comm A (comm G A) = comm A (comm H A) + comm A (comm (bare N h) A) := by
        unfold G
        rw [split]
        change A*((H+bare N h)*A-A*(H+bare N h))-((H+bare N h)*A-A*(H+bare N h))*A =
          A*(H*A-A*H)-(H*A-A*H)*A + (A*(bare N h*A-A*bare N h)-(bare N h*A-A*bare N h)*A)
        simp only [mul_add,add_mul,sub_mul,mul_sub]
        abel
      unfold T
      rw [hs,expval,add_apply,inner_add_right,Complex.add_re]
      rfl
    have hb : |expval (comm A (comm H A)) ψ| ≤ D*N :=
      (abs_expval_le _ _ g.unit).trans (hd u v w hu)
    linarith only [he,magnetization g hH,(abs_le.mp hb).1]
  have h₃ : expval (third G A) ψ ≤ N/2*h^3 + L*N*h^2 := by
    have hb : |expval (third G A - third (bare N h) A) ψ| ≤ L*N*h^2 :=
      (abs_expval_le _ _ g.unit).trans (ht u v w hu)
    have he : expval (third G A - third (bare N h) A) ψ =
        expval (third G A) ψ - h^3*expval (jx N) ψ := by
      rw [←third_signal hu hp h,expval,sub_apply,inner_sub_right,Complex.sub_re]
      rfl
    linarith only [he,(abs_le.mp hb).2,mul_le_mul_of_nonneg_left
      (abs_le.mp (mean_magnitude ψ g.unit)).2 (show 0 ≤ h^3 by positivity)]
  have h₂ : ‖A ψ‖^2 ≤ q*N/4 := by
    change (N:ℝ) * variance (spin u v w) ψ ≤ _ at hv
    rw [variance,expval_square (spin_symmetric N u v w),spin_mean,hp,zero_pow
      (by decide : 2 ≠ 0),sub_zero] at hv
    apply (mul_le_mul_iff_of_pos_left hn).mp
    unfold A
    linarith only [hv,mul_le_mul_of_nonneg_left (mean_sq g.unit) hq]
  refine cost hn hh (by positivity) hL hq hT (sq_nonneg _) h₁ h₃ h₂ ?_
  rw [←pow_mul]
  exact g.third_expectation (spin_symmetric _ _ _ _)

end Squeezing.FieldGround.High
