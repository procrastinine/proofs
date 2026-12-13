module

public import Squeezing.VelocityPointerTail

@[expose] public section

/-!
# Uniform changes of the rescaled axial charge

For each measured component assume the first two axial commutators are
bounded by one, as for the two intensive spins. No matrix entry in the
distribution of incoming charges needs to be discarded.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {N : ℕ} {Q A X Y : Op N} {R ε β k : ℝ}

def Slow (Q B : Op N) := ‖comm Q B‖ ≤ 1 ∧ ‖comm Q (comm Q B)‖ ≤ 1

theorem first_scaled (Q A : Op N) (ε : ℝ) : comm (axial Q ε) A = (ε:ℂ) • comm Q A := by
  rw [axial,comm_eq,comm_eq,scalar_mul,mul_scalar,smul_sub]

theorem second_scaled (Q A : Op N) (ε : ℝ) :
    comm (axial Q ε) (comm (axial Q ε) A) = (ε:ℂ)^2 • comm Q (comm Q A) := by
  rw [first_scaled,first_scaled,comm_scalar,smul_smul,←sq]

theorem first_pulse (h : Pulse (Slow Q) A) (he : 0 ≤ ε) :
    ‖comm (axial Q ε) A‖ ≤ 2*ε := by
  obtain ⟨B,hb,p,rfl⟩ := h
  rw [first_scaled,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,mul_comm]
  exact mul_le_mul_of_nonneg_right ((p.turn_bound Q).trans
    (mul_le_of_le_one_right (by norm_num) hb.1)) he

theorem second_pulse (h : Pulse (Slow Q) A) (ε : ℝ) :
    ‖comm (axial Q ε) (comm (axial Q ε) A)‖ ≤ 6*ε^2 := by
  obtain ⟨B,hb,p,rfl⟩ := h
  rw [second_scaled,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  refine mul_le_mul_of_nonneg_right ((p.double Q Q).trans ?_) (sq_nonneg _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb.1 2
  linarith only [hb.2,hh]

theorem second_train (p : Meter X) (s : Meter Y) (x : Slow Q X) (y : Slow Q Y)
    (hr : 1 ≤ R) (j : Outcome (width R)) :
    ‖comm (axial Q R⁻¹) (comm (axial Q R⁻¹) (train p s j))‖ ≤ 648 := by
  have hr' := zero_lt_one.trans_le hr
  have h := Word.second (pulse_unit _) (train_word p s x y j)
    (fun _ c => first_pulse c (by positivity : 0 ≤ R⁻¹))
    (by positivity) (fun _ c => second_pulse c R⁻¹)
  have hn := train_length hr j
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 6*(R⁻¹)^2))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
      (sq_nonneg _))).trans ?_)
  field_simp
  nlinarith

theorem discard_norm (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] :
    ∑ j : Outcome w, ‖discard p s j‖^2 = 1 := by
  simp only [discard_eq,norm_smul,CStarRing.norm_of_mem_unitary (train_unit p s _),
    Complex.norm_real,Real.norm_eq_abs,mul_one,sq_abs,weight_unit]

theorem second_discard (p : Meter X) (s : Meter Y) (x : Slow Q X) (y : Slow Q Y)
    (hr : 1 ≤ R) :
    ∑ j : Outcome (width R),
      ‖comm (axial Q R⁻¹) (comm (axial Q R⁻¹) (discard p s j))‖^2 ≤ 648^2 := by
  conv_rhs => rw [←one_mul ((648:ℝ)^2),←weight_unit (width R),Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [discard_eq,comm_scalar,comm_scalar,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (second_train p s x y hr j) 2) (sq_nonneg _)

theorem state_tail {m : Magnet N} (b : m.Frame) (p : Meter X) (s : Meter Y)
    (x : Slow m.Q X) (y : Slow m.Q Y) (hr : 1 ≤ R) (hk : 0 < k) (β : ℝ) :
    Ward.prepared (state m.H m.Q p s (width R) β) (remnant b R⁻¹ k) ^ 2 ≤
      2*thermal m.H (remnant b R⁻¹ (k/2)) β ^ 2 + 8/k^2 * 648^2 := by
  have h := tail_prepared b (state_compatible m.hH m.hQ p s (width R) β) R⁻¹ hk
  rw [discard_norm,mul_one] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (second_discard p s x y hr) (by positivity)) _)

theorem half_cut : Tendsto (fun z : ℝ × ℕ => (z.1/2,z.2)) successive successive := by
  intro s hs
  have ht := tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
  exact eventually_curry_iff.mpr (ht.eventually (eventually_curry_iff.mp hs))

theorem state_tail_limit {d : Scale} {r : ℝ} {a : Sample d β r} {u : ℕ → ℝ}
    (h : Static a) (hu : Window d u) (hp : Tendsto (fun n => a.response n (u n)) atTop (𝓝 1))
    (b : ∀ n, (a.m n).Frame) {R : ℕ → ℝ} (hr : ∀ n, 1 ≤ R n)
    (he : ∀ n, d.step n = (R n)⁻¹)
    {X Y : ∀ n, Op (a.size n)} (p : ∀ n, Meter (X n)) (s : ∀ n, Meter (Y n))
    (x : ∀ n, Slow (a.m n).Q (X n)) (y : ∀ n, Slow (a.m n).Q (Y n)) :
    Tendsto (fun z => Ward.prepared
      (state (a.m z.2).H (a.m z.2).Q (p z.2) (s z.2) (width (R z.2)) β)
      (remnant (b z.2) (d.step z.2) z.1)) successive (𝓝 0) := by
  have h₁ := (((thermal_tails h hu hp b).comp half_cut).pow 2).const_mul 2
  have h₂ := (((tendsto_inv_atTop_zero.comp cut).pow 2).const_mul 8).mul_const ((648:ℝ)^2)
  have hh := h₁.add h₂
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at hh
  apply vanish_sq (Eventually.of_forall fun _ => Ward.prepared_nonneg)
  refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hh
  filter_upwards [cut.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  simp only [Function.comp_apply,remnant,he,div_eq_mul_inv,inv_pow] at *
  simpa only [remnant,div_eq_mul_inv,inv_pow] using
    state_tail (b z.2) (p z.2) (s z.2) (x z.2) (y z.2) (hr z.2) hz β

end Squeezing.Velocity.Pointer
