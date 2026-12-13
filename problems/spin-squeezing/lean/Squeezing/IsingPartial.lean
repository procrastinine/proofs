module

public import Squeezing.IsingDephasing

@[expose] public section

/-!
# The finite obstructions with a variable input polarization
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)
open GuardHilbert Protection Conjecture
open Complex (I)
open MixedNoise ChargeLimit HybridGibbs Velocity.Pointer

theorem mixed_response (hn : 2 ≤ N) (hy : expval (jy N) d.ket = 0)
    (hp : 0 < p) (hb : p ≤ 1) (u v : ℝ) :
    u^2*d.mass + normSq (d.signal (p*u) v 0) ≤ N *
      (secondY (d.released p)*u^2 + 2*cross (d.released p)*u*v + v^2) := by
  have he := d.detector_power hn hy (p*u) v
  rw [power] at he
  have hh := d.normal_cost (p*u)
  have ht := mul_le_mul_of_nonneg_left d.mass_le
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.le hb (n:=2))) (sq_nonneg u))
  rw [released,from_sign_y (d.pure_centered hn hy),from_sign_cross]
  change (p*u)^2*d.mass ≤ _ at hh
  linarith only [he,hh,ht]

theorem mixed_aligned (hn : 2 ≤ N) (hy : expval (jy N) d.ket = 0)
    (hp : 0 < p) (hb : p ≤ 1) (hw : Witness (d.released p) q) :
    0 ≤ q ∧ ∃ u v h, Budget d u v 0 h (p*Real.sqrt q) p := by
  obtain ⟨hm,u,v,hu,he⟩ := (d.centered hn hy hp.le hb).plane.mp hw
  have hm' : magnetization (d.released p) = p*((∑ i, d.localX i)/(N:ℝ)) := by
    rw [released,from_sign_magnetization,magnetization,d.pure_mean,←d.x_signal]
    ring
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hc := (d.mixed_response hn hy hp hb u v).trans (mul_le_mul_of_nonneg_left he hn'.le)
  have hq : 0 ≤ q := by
    have hh := (add_nonneg (mul_nonneg (sq_nonneg _) d.mass_nn) (normSq_nonneg _)).trans hc
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right hh hn') (sq_pos_of_ne_zero hm)
  rw [hm'] at hm hc
  let h := |(∑ i, d.localX i)/(N:ℝ)|
  have hh : 0 < h := abs_pos.mpr (right_ne_zero_of_mul hm)
  refine ⟨hq,p*u,v,h,by omega,hp,hb,hh,?_,by positivity,u,rfl,hu,hc.trans_eq ?_⟩
  · unfold h
    rw [abs_div,abs_of_pos hn',mul_div_cancel₀ _ hn'.ne']
  unfold h
  simp only [mul_pow,sq_abs,Real.sq_sqrt hq]
  ring

theorem mixed_readout (hn : 2 ≤ N) (hp : 0 < p) (hb : p ≤ 1)
    (hw : Witness (d.released p) q) :
    0 ≤ q ∧ ∃ t u v h, Budget (d.shift t) u v 0 h (p*Real.sqrt q) p := by
  obtain ⟨t,ht⟩ := d.align
  have he := turn_witness hw t
  rw [d.rotated_release] at he
  obtain ⟨hq,hu⟩ := (d.shift t).mixed_aligned hn ht hp hb he
  exact ⟨hq,t,hu⟩


theorem mixed_finite {V : ℝ} (hn : 2 ≤ N) (hp : 0 < p) (hb : p ≤ 1)
    (hV : d.Reach V)
    (hw : Witness (evolve (propagator d.H t) (Mixed.state N p 0)) q) :
    0 ≤ q ∧ 1 ≤ price (p^2*V) (Real.sqrt (p^2*q)) ∧ 1 ≤ (2+p^2*d.degree)*(p^2*q) := by
  rw [d.polarized_quench] at hw
  obtain ⟨hq,b,u,v,h,H⟩ := (d.scale t).mixed_readout hn hp hb hw
  let e := (d.scale t).shift b
  refine ⟨hq,?_,?_⟩
  · rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
    exact H.finite (show e.Reach V from d.scale_reach hV t)
  have he := H.determinant
  rw [mul_pow,Real.sq_sqrt hq] at he
  have hd := (sq_nonneg h).trans H.strength
  refine he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity))
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg p) e.degree_nn)
    (sub_le_self (1:ℝ) hd)).trans (mul_le_mul_of_nonneg_left (d.degree_scale_le t) (sq_nonneg _))

end Angles

end Squeezing.Ising
