module

public import Squeezing.VelocityPointerDirect

@[expose] public section

/-!
# Initial charge and spin noise

The discarded pulse train changes the normalized axial charge by at
most a constant. The feedback leaves this charge invariant, and
orientation accuracy separately bounds the transverse spin noise.
These estimates hold before any dynamical saturation condition.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

section Finite

variable {N : ℕ} {H Q X Y : Op N} {R β : ℝ}

theorem first_train (p : Meter X) (s : Meter Y) (x : Slow Q X) (y : Slow Q Y)
    (hr : 1 ≤ R) (j : Outcome (width R)) :
    ‖comm (axial Q R⁻¹) (train p s j)‖ ≤ 24 := by
  have hr' := zero_lt_one.trans_le hr
  have h := Word.first (pulse_unit _) (train_word p s x y j)
    (fun _ c => first_pulse c (by positivity : 0 ≤ R⁻¹))
  exact h.trans ((mul_le_mul_of_nonneg_right (train_length hr j)
    (by positivity : 0 ≤ 2*R⁻¹)).trans_eq (by field_simp; ring))

theorem train_charge (h : H.toLinearMap.IsSymmetric) (p : Meter X) (s : Meter Y)
    (x : Slow Q X) (y : Slow Q Y) (hr : 1 ≤ R) (β : ℝ) (j : Outcome (width R)) :
    thermal H (axial Q R⁻¹ * train p s j) β ≤ thermal H (axial Q R⁻¹) β + 24 := by
  have he (A B : Op N) : A*B = B*A + comm A B := by rw [comm_eq,add_sub_cancel]
  rw [he]
  refine (thermal_add h).trans (add_le_add ((thermal_mul h).trans_eq ?_)
    ((thermal_le_norm h).trans (first_train p s x y hr j)))
  rw [CStarRing.norm_of_mem_unitary (train_unit p s j),one_mul]

theorem state_charge (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (p : Meter X) (s : Meter Y) (x : Slow Q X) (y : Slow Q Y) (hr : 1 ≤ R) (β : ℝ) :
    Ward.prepared (state H Q p s (width R) β) (axial Q R⁻¹) ≤
      thermal H (axial Q R⁻¹) β + 24 := by
  have ha := (Charged.zero.mpr (Commute.refl Q)).smul (↑R⁻¹:ℂ)
  rw [axial,(state_compatible h hq p s (width R) β).fixed h hq ha]
  apply (sq_le_sq₀ Velocity.prepared_nonneg (add_nonneg thermal_nonneg (by norm_num))).mp
  rw [Velocity.prepared,Real.sq_sqrt (by positivity)]
  conv_rhs => rw [←one_mul ((_+24:ℝ)^2),←weight_unit (width R),Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [discard_eq,mul_scalar,thermal_smul h,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ thermal_nonneg (train_charge h p s x y hr β j) 2) (sq_nonneg _)

theorem transverse_initial (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (β : ℝ) :
    Ward.prepared (sample H hn β) (jy N) ≤ 26 * Real.sqrt N := by
  have hσ := (sample_compatible h hn β).positive
  have hm := sample_skew h hn zero_lt_one β
  have hN := volume_pos hn
  have hr := Real.sqrt_pos.mpr hN
  rw [Spin.plane_imaginary,prepared_smul hσ,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,one_mul,abs_of_pos hN,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_ofNat,div_one] at hm
  field_simp at hm
  have ht := Real.sq_sqrt hN.le
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [hm,ht]

theorem axial_sq (h : H.toLinearMap.IsSymmetric) (N' : ℝ) (β : ℝ) :
    thermal H (axial (jz N) N') β ^ 2 = N'^2 * gibbs H (jz N^2) β := by
  have hz : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.spin_ladder N).symmetric
  rw [axial,thermal_smul h,mul_pow,thermal_sq h,hz,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,←sq]

end Finite

variable {β χ m : ℝ} {s : Spin.System β χ m}

theorem initial_charge (h : s.Order) :
    ∀ᶠ n in atTop, Ward.prepared (oriented s n) (jz (s.f.sites n)) ≤
      (Real.sqrt (χ/β+1) + 24)*Real.sqrt (s.f.sites n) := by
  have hh := h.axial.div_const β
  filter_upwards [hh.eventually_lt_const (lt_add_one (χ/β))] with n hn
  have ht := state_charge (s.f.hermitian n) (s.transverse n).hQ
    (spinX_slow (s.sites n)) (spinY_slow (s.sites n)) (spacing_large (s.sites n)) β
    (p:=meterX (s.sites n)) (s:=meterY (s.sites n))
  have hr := Real.sqrt_pos.mpr (s.volume n)
  have hi : thermal (s.f.H n) (axial (jz (s.f.sites n)) (Real.sqrt (s.f.sites n))⁻¹) β ≤
      Real.sqrt (χ/β+1) := by
    apply Real.le_sqrt_of_sq_le
    rw [axial_sq (s.f.hermitian n),inv_pow,Real.sq_sqrt (s.volume n).le]
    refine le_trans (le_of_eq ?_) hn.le
    have hβ := s.temp
    field_simp
  have hr' := ht.trans (add_le_add_left hi 24)
  change Ward.prepared (oriented s n) (axial (jz (s.f.sites n))
    (Real.sqrt (s.f.sites n))⁻¹) ≤ _ at hr'
  rw [axial,prepared_smul (oriented_positive s n),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_comm] at hr'
  exact hr'

def initialBound (β χ : ℝ) := 50+Real.sqrt (χ/β+1)

theorem initial_noise (h : s.Order) :
    ∀ᶠ n in atTop, Ward.prepared (oriented s n) (jy (s.f.sites n)) +
        Ward.prepared (oriented s n) (jz (s.f.sites n)) ≤
      initialBound β χ * Real.sqrt (s.f.sites n) := by
  filter_upwards [initial_charge h] with n hn
  exact (add_le_add (transverse_initial (s.f.hermitian n) (s.sites n) β) hn).trans_eq
    (by unfold initialBound; ring)

end Squeezing.Velocity.Pointer
