module

public import Squeezing.FieldGroundFourth

@[expose] public section

/-!
# Fields above the central charge scale

A two-sided comparison of the axial potential with a quadratic plus a
quartic term gives upper and lower squeezing bounds. The lower estimate
uses the transverse energy of the state, so it applies to all readout
directions. The upper estimate uses the full variance of the charge.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinBath ChargeTorque Axial
open scoped InnerProductSpace

variable {N : ℕ} {H K : Op N} {h e E₀ a c b L s m q : ℝ} {ψ z : Space N} {F : ℝ → ℝ}

/-- The energy is normalized at both possible central charges. Away from
them only comparison of values is required. -/
structure Well (F : ℝ → ℝ) (a c L : ℝ) : Prop where
  quadratic : 0 ≤ a
  quartic : 0 ≤ c
  positive : 0 < a+c
  factor : 1 ≤ L
  lower : ∀ x, polynomial a c x ≤ F x
  upper : ∀ x, F x ≤ L * polynomial a c x
  central : ∀ x, |x| ≤ 1/2 → F x = polynomial a c x

theorem polynomial_well (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 < a+c) :
    Well (polynomial a c) a c 1 :=
  ⟨ha,hc,hp,le_rfl,fun _ => le_rfl,fun _ => by rw [one_mul],fun _ _ => rfl⟩

theorem Well.compare (w : Well F a c L) (v : Space N) :
    a*‖jz N v‖^2 + c*‖jz N (jz N v)‖^2 ≤ expval (profile N F) v ∧
    expval (profile N F) v ≤ L*(a*‖jz N v‖^2 + c*‖jz N (jz N v)‖^2) := by
  rw [←polynomial_form]
  refine ⟨QuarticThermal.profile_compare _ _ (fun x _ => w.lower x) _,?_⟩
  rw [QuarticThermal.profile_form,QuarticThermal.profile_form,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (w.upper _) (sq_nonneg _)

/-- An ordered central sector of the rotational reference magnet. -/
def CentralOrder (K : Op N) (L : ℝ) : Prop :=
  0 < (N:ℝ) → ∃ (E q : ℝ) (v : Space N), Ground K E v ∧ jz N v = (q:ℂ) • v ∧
    |q| ≤ 1/2 ∧ N/(4*L) ≤ ‖jx N v‖

/-- A quadratic form comparison allows the perturbation to mix spin
and charge sectors. At central charges only its diagonal matrix elements
are specified. -/
structure WellComparison (H K : Op N) (a c L : ℝ) : Prop where
  quadratic : 0 ≤ a
  quartic : 0 ≤ c
  positive : 0 < a+c
  factor : 1 ≤ L
  hermitian : H.toLinearMap.IsSymmetric
  invariant : Rotational K
  ordered : CentralOrder K L
  lower : ∀ v, expval K v + a*‖jz N v‖^2 + c*‖jz N (jz N v)‖^2 ≤ expval H v
  upper : ∀ v, expval H v ≤ expval K v + L*(a*‖jz N v‖^2 + c*‖jz N (jz N v)‖^2)
  central : ∀ q : ℝ, ∀ v, jz N v = (q:ℂ) • v → |q| ≤ 1/2 →
    expval H v = expval K v + polynomial a c q*‖v‖^2

theorem Well.comparison (w : Well F a c L) (hk : Rotational K) (ho : CentralOrder K L) :
    WellComparison (K+profile N F) K a c L := by
  refine ⟨w.quadratic,w.quartic,w.positive,w.factor,hk.symmetric.add (profile_symmetric _ _),
    hk,ho,?_,?_,?_⟩
  · intro v
    rw [QuarticThermal.form_add,add_assoc]
    exact add_le_add_right (w.compare v).1 _
  · intro v
    rw [QuarticThermal.form_add]
    exact add_le_add_right (w.compare v).2 _
  intro q v hz hq
  rw [QuarticThermal.form_add]
  congr 1
  rw [expval,profile_eigen _ hz,inner_smul_right,Complex.re_ofReal_mul,norm_square,w.central _ hq]

theorem WellComparison.energy (w : WellComparison H K a c L)
    (g₀ : Ground (field K (jx N) h) E₀ z) (g : Ground (field H (jx N) h) e ψ)
    (hh : 0 < h) (hs : 1 ≤ s) (hb : 0 < b) (hu : h*N ≤ b*s^2) (hl : a+c*s ≤ b) :
    e - E₀ ≤ 13*L*b*s := by
  obtain ⟨E,v,gv⟩ := quadratic_ground w.invariant b h
  obtain ⟨he,_,hw⟩ := quadratic_trial w.invariant g₀ gv hb hh hs hu
  have ht := g.minimum v
  rw [gv.unit,one_pow,mul_one,field_form] at ht
  have hf := gv.mean
  rw [field_form,system_energy] at hf
  have hL : 0 ≤ L := zero_le_one.trans w.factor
  have hs' : 0 ≤ s := zero_le_one.trans hs
  have h₁ : a ≤ b := by linarith only [hl,mul_nonneg w.quartic hs']
  have h₂ : c*s ≤ b := by linarith only [hl,w.quadratic]
  have h₃ : a*‖jz N v‖^2+c*‖jz N (jz N v)‖^2+(expval (field K (jx N) h) v - E₀) ≤ 13*b*s := by
    rw [field_form]
    linarith only [he,hf,mul_le_mul_of_nonneg_left hw w.quartic,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖jz N v‖),
      mul_le_mul_of_nonneg_right h₂ hs']
  have h₄ := g₀.minimum v
  rw [gv.unit,one_pow,mul_one] at h₄
  have h₅ := mul_le_mul_of_nonneg_right w.factor (sub_nonneg.mpr h₄)
  rw [field_form] at h₃ h₅
  linarith only [ht,w.upper v,mul_le_mul_of_nonneg_left h₃ hL,h₅]

theorem WellComparison.spin_cost (w : WellComparison H K a c L)
    (g₀ : Ground (field K (jx N) h) E₀ z) (g : Ground (field H (jx N) h) e ψ) :
    a*‖jz N ψ‖^2 + c*(‖jz N ψ‖^2)^2 ≤ e-E₀ := by
  have hf := g.mean
  rw [field_form] at hf
  have hl := g₀.minimum ψ
  rw [g.unit,one_pow,mul_one,field_form] at hl
  linarith only [hf,hl,w.lower ψ,mul_le_mul_of_nonneg_left (charge_fourth g.unit) w.quartic]

/-- If hN is below the energy scale s²(a+cs), the second charge moment
is at most 13Ls. -/
theorem WellComparison.axial (w : WellComparison H K a c L)
    (g : Ground (field H (jx N) h) e ψ)
    (hh : 0 < h) (hs : 1 ≤ s) (hu : h*N ≤ (a+c*s)*s^2) :
    ‖jz N ψ‖^2 ≤ 13*L*s := by
  have hb : 0 < a+c*s := by linarith only [w.positive,mul_le_mul_of_nonneg_left hs w.quartic]
  obtain ⟨E₀,z,g₀⟩ := base_ground w.invariant h
  have he := (w.spin_cost g₀ g).trans (w.energy g₀ g hh hs hb hu le_rfl)
  rcases le_total (‖jz N ψ‖^2) s with h|h
  · linarith only [h,hs,mul_le_mul_of_nonneg_right w.factor (zero_le_one.trans hs)]
  apply (mul_le_mul_iff_of_pos_left hb).mp
  linarith only [he,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (sq_nonneg ‖jz N ψ‖)) w.quartic]

/-- Above the same energy scale the total transverse noise is bounded.
The estimate becomes stronger with increasing s. -/
theorem WellComparison.transverse (w : WellComparison H K a c L)
    (g : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ))
    (hh : 0 < h) (hs : 1 ≤ s) (hl : (a+c*s)*s^2 ≤ h*N) :
    s * (‖jy N ψ‖^2 + ‖jz N ψ‖^2) ≤ s*N/2 + 13*L*(N:ℝ)^2 := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  let b := h*N/s^2
  have hb : 0 < b := by unfold b; positivity
  have heq : b*s^2 = h*N := div_mul_cancel₀ _ (by positivity)
  have hd : a+c*s ≤ b := (le_div_iff₀ (by positivity)).mpr hl
  obtain ⟨E₀,z,g₀⟩ := base_ground w.invariant h
  have he := w.energy g₀ g hh hs hb heq.ge hd
  have hf := g.mean
  rw [field_form] at hf
  have ht := transverse_energy w.invariant hh g₀.minimum ψ
  rw [field_form,g.unit,one_pow,mul_one] at ht
  have hx : expval K ψ - h*expval (jx N) ψ - E₀ ≤ 13*L*b*s := by
    linarith only [hf,he,w.lower ψ,mul_nonneg w.quadratic (sq_nonneg ‖jz N ψ‖),
      mul_nonneg w.quartic (sq_nonneg ‖jz N (jz N ψ)‖)]
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [mul_le_mul_of_nonneg_left ht hs'.le,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ s*N by positivity),
    mul_le_mul_of_nonneg_left (abs_le.mp (mean_magnitude ψ g.unit)).2
      (show 0 ≤ h*s by positivity),congrArg (fun x : ℝ => 13*L*N*x) heq]

theorem WellComparison.floor (w : WellComparison H K a c L)
    (g : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ))
    (hh : 0 < h) (hs : 1 ≤ s) (hl : (a+c*s)*s^2 ≤ h*N)
    (hm : 0 < m) (hx : m*N ≤ expval (jx N) ψ) (hw : squeezeWitness ψ q) :
    m^2*s ≤ 3*q*(s/2 + 13*L*N) := by
  have hq : 0 < q := pos_of_mul_pos_left (zero_lt_one.trans_le (heisenberg g.unit hw)) hn.le
  apply (mul_le_mul_iff_of_pos_right hn).mp
  linarith only [mul_le_mul_of_nonneg_left (cost_floor hn hm g.unit hx hw)
    (zero_le_one.trans hs),mul_le_mul_of_nonneg_left (w.transverse g hn hh hs hl) hq.le]

end Squeezing.FieldGround
