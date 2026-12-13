module

public import Squeezing.ChargeLimitShot
public import Squeezing.ChargeLimitVariance

@[expose] public section

/-!
# Attaining any coefficient above two with an even charge Hamiltonian
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

variable {a c r l ε : ℝ}
open Axial (profile profile_apply profile_symmetric)
open DiffuseSpin (detector)

theorem shape_cost (hn : 2 ≤ N) (hp : 0 < p) (hb : p ≤ 1) (hr : 0 ≤ r) (hr' : r < 1)
    (hu : 1 ≤ u) (hk : 1 ≤ r*u) (ht : N*p^2 * Real.exp (-((r*u)^2/2)) ≤ 1)
    (hx : 0 < 1-4/u^2) (hq : 0 ≤ q)
    (he : (1+extra r/u)*u^2 ≤ q*(N*p^4)*(1-4/u^2)^2) :
    Witness (shaped N (shape r (unitSlope N u)) p) q := by
  have hu' := zero_lt_one.trans_le hu
  have hm := contrast_bound hn hr hr'.le hp.le hu'
  have hd := shaped_centered hn (shape_even r (unitSlope N u)) hp.le hb
  apply trial_axis hd ((mul_pos hp hx).trans_le hm) hq (p*(√N/u))
  refine (variance_bound hn hr hr' hp.le hb hu hk ht).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hp hx).le hm 2)
    (sq_nonneg (p*(√N/u)))) hq)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu')
  rw [mul_pow p (√N/u),div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine he.trans_eq ?_
  field_simp

theorem calibrated (ha : 2 < a) (hl : 1 < l) (hr : r = √(2/a)) :
    l * Real.exp (-((r*threshold a l)^2/2)) = 1 := by
  have ha' : 0 < a := by linarith
  rw [mul_pow,hr,Real.sq_sqrt (by positivity),threshold_sq ha' hl,
    show 2/a*(a*Real.log l)/2 = Real.log l by field_simp,Real.exp_neg,
    Real.exp_log (zero_lt_one.trans hl),mul_inv_cancel₀ (zero_lt_one.trans hl).ne']

theorem shape_margin (ha : 0 < a) (hac : a < c) (r : ℝ) (hε : 0 < ε) :
    ∀ᶠ l in atTop, (1 + extra r / threshold a l) * a ≤
      c * (1-4/threshold a l ^ 2)^2 ∧ 4/threshold a l^2 < min 1 ε := by
  have ht := threshold_top ha
  have hy := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).sub hy
  have h2 := (((tendsto_const_nhds (x:=extra r)).div_atTop ht).const_add 1).mul_const a
  have h3 := (h1.pow 2).const_mul c
  rw [add_zero,one_mul] at h2
  rw [sub_zero,one_pow,mul_one] at h3
  obtain ⟨b,hb,hb'⟩ := exists_between hac
  filter_upwards [h2.eventually_le_const hb,h3.eventually_const_le hb',
    hy.eventually_lt_const (lt_min one_pos hε)] with l h₁ h₂ h₃
  exact ⟨h₁.trans h₂,h₃⟩

/-- The energy is a function of the total charge alone. It is even and the
measurement is taken at time one. The fractional loss of contrast can be
made arbitrarily small, uniformly in the input polarization. -/
theorem achieve (hc : 2 < c) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ {N : ℕ} {p : ℝ}, 0 < p → p ≤ 1 → 2 ≤ N → L₀ ≤ N*p^2 →
      ∃ f : ℝ → ℝ, (∀ x, f (-x) = f x) ∧
        p*(1-ε) ≤ magnetization (shaped N f p) ∧
        Witness (shaped N f p) (c * Real.log (N*p^2)/(N*p^4)) := by
  obtain ⟨a,ha,hac⟩ := exists_between hc
  have ha' : 0 < a := by linarith
  let r := √(2/a)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr' : r < 1 := by
    apply (sq_lt_sq₀ hr.le zero_le_one).mp
    rw [show r^2 = 2/a from Real.sq_sqrt (by positivity),one_pow,div_lt_one ha']
    exact ha
  have ht := threshold_top ha'
  have hh := (eventually_gt_atTop (1:ℝ)).and ((ht.eventually (eventually_ge_atTop 1)).and
    (((ht.const_mul_atTop hr).eventually (eventually_ge_atTop 1)).and
      (shape_margin ha' hac r hε)))
  obtain ⟨L₀,hL⟩ := eventually_atTop.1 hh
  refine ⟨L₀,?_⟩
  intro n p hp hb hn hl
  obtain ⟨h1,h2,h3,h4,h5⟩ := hL _ hl
  let u := threshold a (n*p^2)
  have hu : 0 < u := zero_lt_one.trans_le h2
  refine ⟨shape r (unitSlope n u),shape_even _ _,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (lt_min_iff.mp h5).2.le _) hp.le) (contrast_bound hn hr.le hr'.le hp.le hu)
  have hN : 0 < n := by omega
  have hlog := Real.log_pos h1
  have hc' := ha'.trans hac
  refine shape_cost hn hp hb hr.le hr' h2 h3 (calibrated ha h1 rfl).le
    (sub_pos.mpr (lt_min_iff.mp h5).1) (by positivity) ?_
  rw [div_mul_cancel₀ _ (by positivity : (n:ℝ)*p^4 ≠ 0)]
  exact (show (1+extra r / u)*u^2 = (1+extra r/u)*a*Real.log (n*p^2) by
      rw [mul_assoc,←threshold_sq ha' h1]).le.trans
    ((mul_le_mul_of_nonneg_right h4 hlog.le).trans_eq (by ring))

end Squeezing.ChargeLimit
