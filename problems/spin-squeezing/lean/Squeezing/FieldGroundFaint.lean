module

public import Squeezing.FieldGroundLayerScale
public import Squeezing.FieldGroundReadoutOrder

@[expose] public section

/-!
# Heisenberg squeezing below the contrast threshold

A neutral ground vector forces integral charge on the full space.
Consequently the absolute charge mean is bounded by its second moment.
This allows a perpendicular readout even when the spin mean is tiny.
A strict zero-field stiffness inequality and ordered ground vector
give Heisenberg cost at every sufficiently small positive field.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinBath ChargeTorque Axial
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {h e E a κ D ρ : ℝ} {ψ v : Space N}

theorem neutral_mean_bound (hz : jz N v = ((0:ℝ):ℂ) • v) (hu : ‖v‖=1)
    (x : Space N) : |expval (jz N) x| ≤ ‖jz N x‖^2 := by
  obtain ⟨y,hy⟩ := actual_charge hz hu
  rw [expval,PiLp.inner_apply,Complex.re_sum,EuclideanSpace.norm_sq_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
  refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
  obtain ⟨n,hn⟩ := charge_difference z' y
  rw [hy,sub_zero] at hn
  change ‖x z'‖*‖(∑ i,z z' i)*x z'‖ ≤ ‖(∑ i,z z' i)*x z'‖^2
  rw [ChainPhase.z_sum,←Complex.ofReal_ofNat,←Complex.ofReal_div,hn,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,sq]
  rcases eq_or_ne n 0 with h|h
  · simp [h]
  have hn' : 1 ≤ |(n:ℝ)| := by exact_mod_cast (Int.one_le_abs h)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hn') (by positivity)

def faintCost (ρ : ℝ) : ℝ := (ρ/2+Real.sqrt ρ)^2

theorem faint_readout (hn : 0 < (N:ℝ)) (hu : ‖ψ‖=1) (hρ : 0 < ρ)
    (hx : 0 < expval (jx N) ψ)
    (hz : |expval (jz N) ψ| ≤ ‖jz N ψ‖^2)
    (hv : (N:ℝ)^2*‖jz N ψ‖^2 ≤ ρ*(expval (jx N) ψ)^2) :
    squeezeWitness ψ (faintCost ρ/N) := by
  let x := expval (jx N) ψ
  let y := expval (jy N) ψ
  let z := expval (jz N) ψ
  let r := Real.sqrt (x^2+z^2)
  change 0 < x at hx
  change (N:ℝ)^2*‖jz N ψ‖^2 ≤ ρ*x^2 at hv
  have hr : r^2 = x^2+z^2 := Real.sq_sqrt (by positivity)
  have hx' : x ≤ r := le_of_sq_le_sq (by rw [hr]; exact le_add_of_nonneg_right (sq_nonneg _))
    (Real.sqrt_nonneg _)
  have hr' := hx.trans_le hx'
  have h₁ : (N:ℝ)*(|(-z)/r| * ‖jx N ψ‖) ≤ ρ*x/2 := by
    rw [abs_div,abs_neg,abs_of_pos hr']
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (div_le_div_of_nonneg_right hz hr'.le) (x_norm hu) (norm_nonneg _)
      (by positivity)) hn.le).trans ?_
    field_simp
    linarith only [hv,mul_le_mul_of_nonneg_left hx' (mul_nonneg hρ.le hx.le)]
  have h₂ : (N:ℝ)*(|x/r| * ‖jz N ψ‖) ≤ Real.sqrt ρ*x := by
    have hxr : |x/r| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_iff₀ hr',one_mul]; exact hx'
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hxr) hn.le).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hρ.le]
    exact hv
  have h₃ : (N:ℝ)*(|(-z)/r| * ‖jx N ψ‖ + |x/r| * ‖jz N ψ‖) ≤
      (ρ/2+Real.sqrt ρ)*x := by linarith only [h₁,h₂]
  change 0 < x^2+y^2+z^2 ∧ _
  refine ⟨by positivity,-z/r,0,x/r,?_,?_,?_⟩
  · field_simp
    linarith only [hr]
  · change -z/r*x+0*y+x/r*z=0
    ring
  refine (mul_le_mul_of_nonneg_left (xz_variance (-z/r) (x/r) ψ) hn.le).trans ?_
  change (N:ℝ)*_ ≤ faintCost ρ/N*(x^2+y^2+z^2)
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,faintCost]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [mul_pow,mul_pow (ρ/2+Real.sqrt ρ)] at h₄
  linarith only [h₄,mul_nonneg (sq_nonneg (ρ/2+Real.sqrt ρ))
    (show 0 ≤ y^2+z^2 by positivity)]

theorem Stiff.neutral (s : Stiff H E κ 0) (g₀ : Ground H E v) (hk : 0 < κ) :
    jz N v = ((0:ℝ):ℂ) • v := by
  have h := s v g₀.unit
  rw [g₀.mean,sub_self,mul_zero,add_zero] at h
  rw [Complex.ofReal_zero,zero_smul]
  by_contra! hz
  exact not_lt.mpr h (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hz)))

theorem Stiff.field_cost (s : Stiff H E κ 0) (g₀ : Ground H E v) (hk : 0 < κ)
    (g : Ground (field H (jx N) h) e ψ) :
    κ*‖jz N ψ‖^2 ≤ N*h*expval (jx N) ψ := by
  have hx : expval (jx N) v = 0 := congrArg Complex.re
    (charge_orthogonal (s.neutral g₀ hk) (Commute.one_left _))
  have ht := g.minimum v
  rw [g₀.unit,one_pow,mul_one,field_form,g₀.mean,hx,mul_zero,sub_zero] at ht
  have he := g.mean
  rw [field_form] at he
  linarith only [s ψ g.unit,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N),
    congrArg (fun x : ℝ => N*x) he]

theorem Stiff.faint (s : Stiff H E κ 0) (g₀ : Ground H E v) (hk : 0 < κ)
    (g : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ)) (hh : 0 < h)
    (ha : 0 < a) (hx : a*h*(N:ℝ)^3 ≤ expval (jx N) ψ) :
    squeezeWitness ψ (faintCost (1/(a*κ))/N) := by
  have hx' := (show 0 < a*h*(N:ℝ)^3 by positivity).trans_le hx
  refine faint_readout hn g.unit (by positivity) hx'
    (neutral_mean_bound (s.neutral g₀ hk) g₀.unit ψ) ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (s.field_cost g₀ hk g)
    (show 0 ≤ a*(N:ℝ)^2 by positivity),mul_le_mul_of_nonneg_right hx hx'.le]

theorem Stiff.faint_ordered (s : Stiff H E κ 0) (g₀ : Ground H E v) (hk : 0 < κ)
    (hc : Commute H (jz N)) (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (ha : 0 < a) (hD : 0 < D)
    (hd : ‖comm (jx N) (comm H (jx N))‖ ≤ D*N)
    (ho : a*(N:ℝ)^2 ≤ ‖jx N v‖^2) (hs : 2*a*h*(N:ℝ)^2 ≤ D) :
    let r := 8*a^2/(5*D)
    r*h*(N:ℝ)^3 ≤ expval (jx N) ψ ∧
      κ*expval (jx N) ψ ≤ h*(N:ℝ)^3 ∧
      squeezeWitness ψ (faintCost (1/(r*κ))/N) := by
  let r := 8*a^2/(5*D)
  have hm : r*h*(N:ℝ)^3 ≤ expval (jx N) ψ := by
    have t := contrast_amplitude (c:=2*a*h*(N:ℝ)^2/D) hc hn g₀ g hh hd ho
      (by positivity) ((div_le_one hD).mpr hs) (div_mul_cancel₀ _ hD.ne').le
    refine le_trans (le_of_eq ?_) t
    unfold r
    ring
  refine ⟨hm,?_,s.faint g₀ hk g hn hh (by positivity) hm⟩
  have hv := contrast_from_charge g.unit (a:=κ/N) (by positivity) hh.le (by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [s.field_cost g₀ hk g])
  rw [div_mul_eq_mul_div,div_le_iff₀ hn] at hv
  linarith only [hv]

end Squeezing.FieldGround
