module

public import Squeezing.GraphDynamicsDuhamel
public import Squeezing.GraphEnergyTorqueBound

@[expose] public section

/-!
# The spin deficit and the measured spin under the same evolution
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open Mixed Velocity GraphEnergy
variable {R C T a b D g r : ℝ} {L m : ℕ} {A Z : Op N} {x : Space N}

def prefactor (C a b : ℝ) := (20*C + b)/a

def escape (N m : ℕ) (R C r : ℝ) := r^m * (10*C*((N:ℝ)+R))

def speed (C T a b : ℝ) := 10*T * prefactor C a b + 1

theorem escape_nonneg (N m : ℕ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    0 ≤ escape N m R C r := by unfold escape; positivity

theorem Controlled.truncated (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (t : ℝ) :
    ‖shifted N R (propagator (restrict A L) t x)‖ ≤ prefactor C a b * R * ‖x‖ := by
  have hp := h.compress L
  have hR := zero_le_one.trans h.radius
  have hC := h.scale
  have hv := (hx.mono (Nat.zero_le L)).propagate A t
  have ht := hp.graph_norm hb hc.compress hv
  have he : restrict A L (propagator (restrict A L) t x) =
      propagator (restrict A L) t (restrict A L x) :=
    DFunLike.congr_fun (propagator_commutes (Commute.refl (restrict A L)) t).symm.eq x
  rw [he,time_norm hp.symm,time_norm hp.symm] at ht
  have he' := (hp.action x).trans (mul_le_mul_of_nonneg_left
    (hx.shifted_norm hR) (by positivity))
  rw [Nat.cast_zero,zero_add] at he'
  rw [prefactor,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [ht,he',mul_le_mul_of_nonneg_right h.radius
    (mul_nonneg hC (norm_nonneg x))]

theorem Controlled.torque_action (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (hz : Controlled (torque Z A) R T) (t : ℝ) :
    ‖(A*Z-Z*A) (propagator (restrict A L) t x)‖ ≤
      10*T * (prefactor C a b * R * ‖x‖) := by
  have ht := (hz.action _).trans (mul_le_mul_of_nonneg_left
    (h.truncated hc ha hb hx t) (mul_nonneg (by norm_num) hz.scale))
  rw [torque,TowerIdentity.comm,smul_apply,norm_smul,Complex.norm_I,one_mul,sub_apply,
    norm_sub_rev] at ht
  rw [sub_apply]
  exact ht

theorem Barrier.trajectory (h : Barrier (restrict A L) L m D g r) (hw : Controlled A R C)
    (hx : Below 0 x) (t : ℝ) :
    ‖propagator (restrict A L) t x - propagator A t x‖ ≤
      |t| * (escape N m R C r * ‖x‖) :=
  compare_flow hw.symm (h.leak hw hx) t

theorem loss_le (hR : 0 ≤ R) (v : Space N) : ‖loss N v‖ ≤ ‖shifted N R v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [shifted,loss,norm_weight,norm_weight,moment,moment]
  apply Finset.sum_le_sum
  intro i _
  gcongr
  exact le_add_of_nonneg_right hR

theorem loss_global (v : Space N) : ‖loss N v‖ ≤ (N:ℝ) * ‖v‖ := by
  have ht := (Below.global v).shifted_norm (le_refl (0:ℝ))
  rw [add_zero] at ht
  exact (loss_le (le_refl _) v).trans ht

theorem Barrier.trapped (h : Barrier (restrict A L) L m D g r) (hw : Controlled A R C)
    (hc : Coercive A L R a b) (ha : 0 < a) (hb : 0 ≤ b)
    (hx : Below 0 x) (t : ℝ) :
    ‖loss N (propagator A t x)‖ ≤
      (prefactor C a b * R + |t| * N * escape N m R C r) * ‖x‖ := by
  have hs := (loss_le (zero_le_one.trans hw.radius) _).trans (hw.truncated hc ha hb hx t)
  have ht := (loss_global _).trans (mul_le_mul_of_nonneg_left (h.trajectory hw hx t)
    (Nat.cast_nonneg _))
  rw [map_sub,norm_sub_rev] at ht
  apply (norm_le_norm_sub_add _ (loss N (propagator (restrict A L) t x))).trans
  exact (add_le_add ht hs).trans_eq (by ring)

theorem Barrier.action (h : Barrier (restrict A L) L m D g r) (hw : Controlled A R C)
    (hc : Coercive A L R a b) (ha : 0 < a) (hb : 0 ≤ b)
    (hx : Below 0 x) (hz : Controlled (torque Z A) R T) (t : ℝ) :
    ‖(translate A Z t - Z) x‖ ≤
      |t| * (10*T * prefactor C a b * R + 2*‖Z‖*escape N m R C r) * ‖x‖ := by
  exact (compare_spin hw.symm (h.leak hw hx) (hw.torque_action hc ha hb hx hz) t).trans_eq
    (by unfold escape; ring)

theorem Barrier.measured (h : Barrier (restrict A L) L m D g r) (hw : Controlled A R C)
    (hc : Coercive A L R a b) (ha : 0 < a) (hb : 0 ≤ b)
    (hx : Below 0 x) (hn : ‖x‖ = 1) (hz : Controlled (torque Z A) R T)
    (hsize : ‖Z‖ ≤ (N:ℝ)/2) (he : N * escape N m R C r ≤ 1) (t : ℝ) :
    ‖(translate A Z t - Z) x‖ ≤ |t| * (speed C T a b * R) := by
  apply (h.action hw hc ha hb hx hz t).trans
  rw [hn,mul_one,speed]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hn' := escape_nonneg N m (zero_le_one.trans hw.radius) hw.scale h.ratio
  linarith only [mul_le_mul_of_nonneg_right hsize hn',he,hw.radius]

end Squeezing.GraphDynamics
