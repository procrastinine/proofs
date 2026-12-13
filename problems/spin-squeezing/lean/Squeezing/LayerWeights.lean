module

public import Squeezing.LayerForm

@[expose] public section

/-!
# Bounds after tracing out the dimers

An affine lower bound on the exponential and the exact variance
give a lower Gaussian bound. The upper bound follows from the
quadratic form. The total energy, after removing the exchange and
the uncoupled dimer mean, has a uniformly bounded contribution at
each measured charge with Gaussian decay.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Exchange Dimer

namespace Form

variable {n : ℕ} {κ α c C : ℝ} (F : Form)

def w (n : ℕ) (κ α q : ℝ) :=
  E (n:=n) κ α (fun x => F.kernel α q (ell x))

def dw (n : ℕ) (κ α q : ℝ) :=
  E (n:=n) κ α (fun x => F.flux α q (ell x))

def remainder (n : ℕ) (κ α q : ℝ) :=
  E (n:=n) κ α (fun x =>
    (F.value q (ell x)+energy κ x-(n:ℝ)*meanBond κ α)*F.kernel α q (ell x))

def rate (c : ℝ) := c*F.lower/2

def costBound (κ c C : ℝ) := 2/c + κ * F.lip C/2

theorem rate_pos (hc : 0 < c) : 0 < F.rate c := by
  have := F.lower_pos
  unfold rate
  positivity

theorem costBound_pos (hκ : 0 ≤ κ) (hc : 0 < c) (hC : 0 < C) :
    0 < F.costBound κ c C := by
  have := F.lip_pos hC
  unfold costBound
  positivity

theorem w_pos (n : ℕ) (κ α q : ℝ) : 0 < F.w n κ α q :=
  E_pos _ _ (fun _ => F.pos _ _ _)

theorem w_upper (n : ℕ) (κ : ℝ) (hc : 0 < c) (hl : c ≤ α) (q : ℝ) :
    F.w n κ α q ≤ Real.exp (-(c*F.lower)*q^2) := by
  have := F.lower_pos
  apply le_trans _ (E_const n κ α _).le
  apply E_mono
  intro x
  apply (F.gaussian (hc.trans_le hl).le _ _).trans
  rw [Real.exp_le_exp]
  linear_combination (F.lower*q^2)*hl

theorem w_one (n : ℕ) (κ : ℝ) (hα : 0 ≤ α) (q : ℝ) : F.w n κ α q ≤ 1 :=
  (E_mono κ α (fun x : Config (2*n) => F.kernel_le hα q (ell x))).trans_eq (E_const n κ α 1)

theorem w_lower (hn : 0 < n) (κ : ℝ) (hα : 0 ≤ α) (hu : α ≤ C) (q : ℝ) :
    Real.exp (-(C*F.d)) * Real.exp (-(C*F.a)*q^2) ≤ F.w n κ α q := by
  let y := -(C*F.d) - C*F.a*q^2
  let g t := Real.exp y * (1 + C*F.d*(nu κ α-t^2))
  have hv := nu_lt κ α
  have hh := hα.trans hu
  have hd := F.hd
  have ha := F.ha
  have he (t : ℝ) : g t ≤ F.kernel α q t := by
    have h₁ := mul_le_mul_of_nonneg_left (F.upper_bound q t) hα
    have h₂ := mul_le_mul_of_nonneg_right hu
      (show 0 ≤ F.a*q^2 + F.d*t^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (hv.le.trans (by norm_num : (1:ℝ)/2 ≤ 1))
      (show 0 ≤ C*F.d by positivity)
    have h₄ : 1 + C*F.d*(nu κ α-t^2) ≤ Real.exp (-α*F.value q t - y) := by
      apply le_trans _ (Real.add_one_le_exp _)
      unfold y
      linarith only [h₁,h₂,h₃]
    apply (mul_le_mul_of_nonneg_left h₄ (Real.exp_pos y).le).trans_eq
    rw [←Real.exp_add,kernel]
    congr 1
    ring
  have ht := E_mono κ α (fun x : Config (2*n) => he (ell x))
  unfold g at ht
  rw [E_mul,E_add,E_const,E_mul,E_sub,E_const,second hn,sub_self,mul_zero,
    add_zero,mul_one] at ht
  rw [←Real.exp_add,show -(C*F.d) + -(C*F.a)*q^2 = y by unfold y; ring]
  exact ht

theorem value_bound (hc : 0 < c) (hl : c ≤ α) (q l : ℝ) :
    F.value q l * F.kernel α q l ≤ (2/c)*Real.exp (-(F.rate c)*q^2) := by
  have hv := F.nonneg q l
  have hf : F.value q l ≤ (2/c)*Real.exp (c*F.value q l/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_right hf (F.pos _ _ _).le).trans
  rw [mul_assoc,kernel,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,rate]
  linear_combination F.value q l*hl + (c/2)*F.lower_bound q l

theorem remainder_bound (hn : 0 < n) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hl : c ≤ α) (hu : α ≤ C) (q : ℝ) :
    |F.remainder n κ α q| ≤ F.costBound κ c C * Real.exp (-(F.rate c)*q^2) := by
  let z := Real.exp (-(F.rate c)*q^2)
  let f x := F.value q (ell (n:=n) x)*F.kernel α q (ell x)
  let g (x : Config (2*n)) := (energy κ x-(n:ℝ)*meanBond κ α)*F.kernel α q (ell x)
  have he : F.remainder n κ α q = E κ α f + E κ α g := by
    rw [remainder,←E_add]
    congr 1
    funext x
    unfold f g
    ring
  have h₁ : |E κ α f| ≤ (2/c)*z := by
    apply E_bound
    intro x
    unfold f
    rw [abs_of_nonneg (mul_nonneg (F.nonneg _ _) (F.pos _ _ _).le)]
    exact F.value_bound hc hl _ _
  have h₂ : |E κ α g| ≤ κ * (F.lip C*z)/2 :=
    bond_covariance hn hκ α (F.smooth hc hl hu q)
  rw [he,costBound]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold z; ring))

theorem has_dw (n : ℕ) (κ α q : ℝ) : HasDerivAt (F.w n κ α) (F.dw n κ α q) q := by
  unfold w dw E
  exact HasDerivAt.fun_sum fun x _ => (F.has_dq α q (ell x)).const_mul _

theorem pointwise (κ : ℝ) (hα : 0 ≤ α) (q l : ℝ) :
    (1+α*F.d*nu κ α)*(F.flux α q l + (α*F.effective κ α*q)*F.kernel α q l) =
      (-α*F.b)*(l*F.kernel α q l - nu κ α*F.flow α q l) := by
  have := nu_pos κ α
  have := F.hd
  rw [flux,flow,dq,dl,effective]
  field_simp
  ring

theorem differential (hn : 0 < n) (κ : ℝ) (hc : 0 < c) (hl : c ≤ α) (hu : α ≤ C)
    (q : ℝ) :
    |F.dw n κ α q + (α*F.effective κ α*q)*F.w n κ α q| ≤
      C*|F.b| * F.lip C * step n * Real.exp (-(F.rate c)*q^2) := by
  have ha := hc.trans_le hl
  have hd := F.hd
  have hv := nu_pos κ α
  have he := congrArg (E (n:=n) κ α)
    (funext fun x => F.pointwise κ ha.le q (ell x))
  rw [E_mul,E_add,E_mul κ α (α*F.effective κ α*q),E_mul κ α (-α*F.b),
    E_sub,E_mul κ α (nu κ α)] at he
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (show 1 ≤ 1+α*F.d*nu κ α by exact le_add_of_nonneg_right (by positivity)))
  rw [dw,w,←abs_of_pos (by positivity : 0 < 1+α*F.d*nu κ α),←abs_mul,he,abs_mul,
    abs_mul (-α),abs_neg,abs_of_pos ha]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    (stein hn κ α (F.smooth hc hl hu q)) (abs_nonneg _) (mul_nonneg (ha.le.trans hu) (abs_nonneg _)))
  unfold rate
  ring_nf
  exact le_rfl

end Form
end Squeezing.Layer.Thermal
