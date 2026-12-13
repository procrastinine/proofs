module

public import Squeezing.LayerStein

@[expose] public section

/-!
# Positive quadratic couplings of the two charges

Write the measured and hidden charges divided by $\sqrt N$ as $q$
and $l$. Every positive definite quadratic coupling admits the same
estimates. The effective measured curvature depends on the variance
of the hidden charge under the uncoupled dimer Gibbs law.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Dimer

structure Form where
  a : ℝ
  b : ℝ
  d : ℝ
  ha : 0 < a
  hd : 0 < d
  det : 0 < a*d-b^2

namespace Form

variable {κ α c C : ℝ} (F : Form)

def value (q l : ℝ) := (F.a*q^2 + 2*F.b*q*l + F.d*l^2)/2

def dq (q l : ℝ) := F.a*q + F.b*l

def dl (q l : ℝ) := F.b*q + F.d*l

def lower := (F.a*F.d - F.b^2)/(2*F.d)

def effective (κ α : ℝ) := F.a - α*F.b^2*nu κ α/(1+α*F.d*nu κ α)

def kernel (α q l : ℝ) := Real.exp (-α*F.value q l)

def flow (α q l : ℝ) := (-α*F.dl q l)*F.kernel α q l

def flux (α q l : ℝ) := (-α*F.dq q l)*F.kernel α q l

theorem lower_pos : 0 < F.lower := div_pos F.det (mul_pos (by norm_num) F.hd)

theorem lower_le : 2*F.lower ≤ F.a := by
  have := F.hd
  rw [lower]
  field_simp
  linarith [sq_nonneg F.b]

theorem lower_bound (q l : ℝ) : F.lower*q^2 ≤ F.value q l := by
  have := F.hd
  rw [lower,value]
  field_simp
  linarith only [sq_nonneg (F.b*q+F.d*l)]

theorem nonneg (q l : ℝ) : 0 ≤ F.value q l :=
  (mul_nonneg F.lower_pos.le (sq_nonneg _)).trans (F.lower_bound q l)

theorem upper_bound (q l : ℝ) : F.value q l ≤ F.a*q^2 + F.d*l^2 := by
  have h := F.nonneg q (-l)
  unfold value at *
  linarith

theorem dl_sq (q l : ℝ) : F.dl q l ^ 2 ≤ 2*F.d*F.value q l := by
  unfold dl value
  linear_combination q^2*F.det.le

theorem dq_sq (q l : ℝ) : F.dq q l ^ 2 ≤ 2*F.a*F.value q l := by
  unfold dq value
  linear_combination l^2*F.det.le

theorem effective_ge (κ : ℝ) (hα : 0 ≤ α) : 2*F.lower ≤ F.effective κ α := by
  have := F.hd
  have := nu_pos κ α
  rw [lower,effective]
  field_simp
  linarith only [sq_nonneg F.b]

theorem effective_pos (κ : ℝ) (hα : 0 ≤ α) : 0 < F.effective κ α :=
  lt_of_lt_of_le (by linarith [F.lower_pos]) (F.effective_ge κ hα)

theorem effective_continuous (κ : ℝ) (hα : 0 ≤ α) : ContinuousAt (F.effective κ) α := by
  have := F.hd
  have := nu_pos κ α
  have h := (nu_continuous κ).continuousAt (x:=α)
  unfold effective
  exact continuousAt_const.sub
    (((continuousAt_id.mul continuousAt_const).mul h).div
      (continuousAt_const.add ((continuousAt_id.mul continuousAt_const).mul h)) (by positivity))

theorem pos (α q l : ℝ) : 0 < F.kernel α q l := Real.exp_pos _

theorem gaussian (hα : 0 ≤ α) (q l : ℝ) :
    F.kernel α q l ≤ Real.exp (-(α*F.lower)*q^2) := by
  rw [kernel,Real.exp_le_exp]
  linear_combination α*F.lower_bound q l

theorem kernel_le (hα : 0 ≤ α) (q l : ℝ) : F.kernel α q l ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (F.nonneg _ _))

theorem has_dl (α q l : ℝ) : HasDerivAt (F.kernel α q) (F.flow α q l) l := by
  have h : HasDerivAt (F.value q) (F.dl q l) l := by
    have hi := hasDerivAt_id' l
    convert! (((hi.const_mul (2*F.b*q)).const_add (F.a*q^2)).add
      ((hi.pow 2).const_mul F.d)).div_const 2 using 1
    unfold dl
    ring
  convert! (h.const_mul (-α)).exp using 1
  unfold flow kernel
  ring

theorem has_dq (α q l : ℝ) :
    HasDerivAt (fun t => F.kernel α t l) (F.flux α q l) q := by
  have h : HasDerivAt (fun t => F.value t l) (F.dq q l) q := by
    have hi := hasDerivAt_id' q
    convert! ((((hi.pow 2).const_mul F.a).add
      ((hi.const_mul (2*F.b)).mul_const l)).add_const (F.d*l^2)).div_const 2 using 1
    unfold dq
    ring
  convert! (h.const_mul (-α)).exp using 1
  unfold flux kernel
  ring

theorem has_ddl (α q l : ℝ) :
    HasDerivAt (F.flow α q) ((α^2*F.dl q l^2-α*F.d)*F.kernel α q l) l := by
  have h : HasDerivAt (F.dl q) F.d l := by
    simpa only [mul_one] using! ((hasDerivAt_id' l).const_mul F.d).const_add (F.b*q)
  convert! (h.const_mul (-α)).mul (F.has_dl α q l) using 1
  unfold flow
  ring

def lip (C : ℝ) := 5*C*F.d

theorem lip_pos (hC : 0 < C) : 0 < F.lip C := by
  have := F.hd
  unfold lip
  positivity

theorem ddl_bound (hα : 0 ≤ α) (q l : ℝ) :
    |(α^2*F.dl q l^2-α*F.d)*F.kernel α q l| ≤
      F.lip α * Real.exp (-(α*F.lower/2)*q^2) := by
  have hd := F.hd
  have hv := F.nonneg q l
  have hk := F.pos α q l
  have h₁ : |α^2*F.dl q l^2-α*F.d| ≤ F.lip α * Real.exp (α*F.value q l/2) := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ α^2*F.dl q l^2),
      abs_of_nonneg (by positivity : 0 ≤ α*F.d),lip]
    have hh := Real.add_one_le_exp (α*F.value q l/2)
    linear_combination α^2*F.dl_sq q l + (5*α*F.d)*hh +
      (α^2*F.d/2)*hv + 4*α*hd.le
  rw [abs_mul,abs_of_pos hk]
  apply (mul_le_mul_of_nonneg_right h₁ hk.le).trans
  rw [mul_assoc,kernel,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold lip; positivity)
  rw [Real.exp_le_exp]
  linear_combination (α/2)*F.lower_bound q l

theorem smooth (hc : 0 < c) (hl : c ≤ α) (hu : α ≤ C) (q : ℝ) :
    Smooth (F.kernel α q) (F.flow α q)
      (F.lip C * Real.exp (-(c*F.lower/2)*q^2)) := by
  have ha := hc.trans_le hl
  have hp := F.lip_pos (ha.trans_le hu)
  refine ⟨by positivity,F.has_dl _ _,lipschitz (F.has_ddl α q) ?_⟩
  intro l
  apply (F.ddl_bound ha.le q l).trans
  apply mul_le_mul _ _ (Real.exp_pos _).le hp.le
  · unfold lip
    have := F.hd
    linear_combination (5*F.d)*hu
  · rw [Real.exp_le_exp]
    have := F.lower_pos
    linear_combination (F.lower*q^2/2)*hl

end Form
end Squeezing.Layer.Thermal
