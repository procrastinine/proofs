module

public import Squeezing.GraphDynamicsMomentCommutator

@[expose] public section

/-!
# Uniform spin-deficit moments along a compressed quantum trajectory
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open Mixed Velocity GraphEnergy
open scoped InnerProductSpace

variable {N L p k l m : ℕ} {R C U a b : ℝ} {A : Op N} {x : Space N}

def momentBase (C a b : ℝ) := (20*C + graphPrice C a b) / a

def momentScale (C a b : ℝ) (p : ℕ) := (momentBase C a b * (1+2*p))^p

def momentCoeff (C a b : ℝ) := momentScale C a b 2

theorem momentBase_one (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b) :
    1 ≤ momentBase C a b := by
  rw [momentBase,le_div_iff₀ ha,graphPrice]
  linarith only [hC,hb,mul_nonneg hC (Real.exp_pos 1).le]

theorem momentScale_nonneg (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b) (p : ℕ) :
    0 ≤ momentScale C a b p := by
  have hh := zero_lt_one.trans_le (momentBase_one hC ha hb)
  unfold momentScale
  positivity

theorem momentCoeff_nonneg (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ momentCoeff C a b := momentScale_nonneg hC ha hb _

theorem momentBase_cancel (C b : ℝ) (ha : 0 < a) :
    a * momentBase C a b = 20*C + graphPrice C a b :=
  mul_div_cancel₀ _ ha.ne'

/-- With enough space in the shift for all p applications of the Hamiltonian,
the same constant works at every order. -/
theorem Controlled.power_flow (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hU : R ≤ U) (p m : ℕ)
    (hm : (m:ℝ)+2*p ≤ U) (hx : Below m x) (hl : Below L x) (t : ℝ) :
    ‖((shifted N U)^p) (propagator (restrict A L) t x)‖ ≤
      (momentBase C a b * U)^p * ‖x‖ := by
  have hw := h.compress L
  have hu := zero_lt_one.trans_le (h.radius.trans hU)
  have hC := h.scale
  have hk := zero_lt_one.trans_le (momentBase_one hC ha hb)
  have hg := graphPrice_nonneg hC ha.le hb
  induction p generalizing m x with
  | zero =>
    rw [pow_zero,one_apply_eq_self,time_norm hw.symm,pow_zero,one_mul]
  | succ p ih =>
    rw [Nat.cast_succ] at hm
    have hs : (m:ℝ)+2*p ≤ U := by linarith only [hm]
    have ht : ((m+2:ℕ):ℝ)+2*p ≤ U := by push_cast; linarith only [hm]
    have hb' : Below L (restrict A L x) := by
      rw [restrict_apply]
      exact below_cut L _
    have h₁ := ih m hs hx hl
    have h₂ := ih (m+2) ht (hx.band hw.band) hb'
    have h₃ := (hw.action x).trans (mul_le_mul_of_nonneg_left
      (hx.shifted_norm (zero_le_one.trans h.radius)) (by positivity))
    have h₄ : ‖restrict A L x‖ ≤ 20*C * U * ‖x‖ := by
      have ht' : (m:ℝ)+R ≤ 2*U := by
        linarith only [hU,hs,Nat.cast_nonneg (α:=ℝ) p]
      exact h₃.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))
        (by positivity : 0 ≤ 10*C)).trans_eq (by ring))
    have hv := hw.power_step hc.compress ha hb hU
      (show 2*(p:ℝ) ≤ U by linarith only [hs,Nat.cast_nonneg (α:=ℝ) m]) (hl.propagate A t)
    have he : restrict A L (propagator (restrict A L) t x) =
        propagator (restrict A L) t (restrict A L x) :=
      DFunLike.congr_fun (propagator_commutes (Commute.refl (restrict A L)) t).symm.eq x
    rw [he] at hv
    apply le_of_mul_le_mul_left _ ha
    refine hv.trans ((add_le_add
      (h₂.trans (mul_le_mul_of_nonneg_left h₄ (by positivity)))
      (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq ?_)
    rw [pow_succ]
    linear_combination -(U * (momentBase C a b * U)^p * ‖x‖) * momentBase_cancel C b ha

theorem Controlled.moment_bound (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (p : ℕ) (t : ℝ) :
    ‖((shifted N R)^p) (propagator (restrict A L) t x)‖ ≤
      (momentBase C a b * (R+2*p))^p * ‖x‖ := by
  have hU : R ≤ R+2*p := le_add_of_nonneg_right (by positivity)
  refine (shifted_power_mono (zero_le_one.trans h.radius) hU p _).trans
    (h.power_flow hc ha hb hU p 0 ?_ hx (hx.mono (Nat.zero_le _)) t)
  rw [Nat.cast_zero,zero_add]
  exact le_add_of_nonneg_left (zero_le_one.trans h.radius)

theorem Controlled.moments (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (p : ℕ) (t : ℝ) :
    ‖((shifted N R)^p) (propagator (restrict A L) t x)‖ ≤
      momentScale C a b p * R^p * ‖x‖ := by
  have hR := zero_lt_one.trans_le h.radius
  have hk := zero_lt_one.trans_le (momentBase_one h.scale ha hb)
  refine (h.moment_bound hc ha hb hx p t).trans ?_
  rw [momentScale,←mul_pow,mul_assoc (momentBase _ _ _)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ?_ hk.le) p) (norm_nonneg _)
  rw [add_mul,one_mul]
  exact add_le_add_right (le_mul_of_one_le_right (by positivity) h.radius) _

theorem Controlled.moment (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (t : ℝ) :
    ‖shifted N R (shifted N R (propagator (restrict A L) t x))‖ ≤
      momentCoeff C a b * R^2 * ‖x‖ := by
  rw [←mul_apply_eq_comp,←sq]
  exact h.moments hc ha hb hx 2 t

end Squeezing.GraphDynamics
