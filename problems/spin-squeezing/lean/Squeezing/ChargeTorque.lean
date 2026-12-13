module

public import Squeezing.Rotational
public import Squeezing.ThermalSumRule
public import Squeezing.Ward

@[expose] public section

/-!
# How much anisotropy does planar order require?

A positive quadratic penalty on the axial spin suppresses charge fluctuations.
The converse estimate below uses an energy-weighted sum rule for X. It
detects whether the anisotropy resolves an extensive range of charges.
-/
noncomputable section
namespace Squeezing.ChargeTorque
open ChainOperators HybridGibbs Conjecture GuardHilbert TowerIdentity
open scoped InnerProductSpace

section Algebra
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem first (K X Y Q : R) (c : ℝ) (hk : Commute K X)
    (hq : Q*X-X*Q = Complex.I • Y) :
    (K + (c:ℂ) • Q^2)*X-X*(K + (c:ℂ) • Q^2) =
      ((c:ℂ)*Complex.I) • (Q*Y+Y*Q) := by
  have hh : Q^2*X-X*Q^2 = Q*(Q*X-X*Q)+(Q*X-X*Q)*Q := by noncomm_ring
  rw [add_mul,mul_add,hk.eq,add_sub_add_left_eq_sub,smul_mul_assoc,mul_smul_comm,
    ←smul_sub,hh,hq,mul_smul_comm,smul_mul_assoc,←smul_add,smul_smul]

theorem second (X Y Q : R) (c : ℝ) (hx : X*Y-Y*X = Complex.I • Q)
    (hq : Q*X-X*Q = Complex.I • Y) :
    X * (((c:ℂ)*Complex.I) • (Q*Y+Y*Q)) -
      (((c:ℂ)*Complex.I) • (Q*Y+Y*Q))*X = ((2*c:ℝ):ℂ) • (Y^2-Q^2) := by
  have hh : X*(Q*Y+Y*Q) - (Q*Y+Y*Q)*X =
      (X*Y-Y*X)*Q+Q*(X*Y-Y*X)-((Q*X-X*Q)*Y + Y*(Q*X-X*Q)) := by noncomm_ring
  have hd : Q*Q+Q*Q-(Y*Y+Y*Y) = -((Y^2-Q^2)+(Y^2-Q^2)) := by noncomm_ring
  rw [mul_smul_comm,smul_mul_assoc,←smul_sub,hh,hx,hq]
  simp only [smul_mul_assoc,mul_smul_comm,←smul_add,←smul_sub,hd,smul_smul,
    mul_assoc (c:ℂ),Complex.I_mul_I,mul_neg_one,neg_smul,smul_neg,neg_neg]
  push_cast
  rw [two_mul,add_smul,smul_add]

end Algebra

variable {N : ℕ} {K : Op N}

def system (K : Op N) (a : ℝ) : Op N := K + (a:ℂ) • (jz N)^2

theorem hermitian (h : Rotational K) (a : ℝ) :
    (system K a).toLinearMap.IsSymmetric := by
  intro u v
  have hq := Axial.profile_symmetric N (fun m => a*m^2)
  rw [Axial.profile_quadratic] at hq
  change ⟪K u + (((a:ℂ) • (jz N)^2) u),v⟫_ℂ =
    ⟪u,K v + (((a:ℂ) • (jz N)^2) v)⟫_ℂ
  rw [inner_add_left,inner_add_right]
  exact congrArg₂ (·+·) (h.symmetric u v) (hq u v)

theorem charge (h : Rotational K) (a : ℝ) : Commute (system K a) (jz N) :=
  h.z.add_left (HybridQuench.commute_scalar ((Commute.refl (jz N)).pow_left 2) _)

theorem torque (h : Rotational K) (a : ℝ) :
    comm (system K a) (jx N) =
      ((a:ℂ)*Complex.I) • (jz N*jy N+jy N*jz N) :=
  first K _ _ _ a h.x (HybridCasimir.spin_algebra N).2.2

theorem double (h : Rotational K) (a : ℝ) :
    comm (jx N) (comm (system K a) (jx N)) =
      ((2*a:ℝ):ℂ) • ((jy N)^2-(jz N)^2) := by
  rw [torque h]
  exact second _ _ _ a (HybridCasimir.spin_algebra N).1 (HybridCasimir.spin_algebra N).2.2

theorem torque_norm (h : Rotational K) (a : ℝ) (ψ : Space N) :
    ‖comm (system K a) (jx N) ψ‖^2 ≤
      2*a^2*(N^2*‖jz N ψ‖^2+‖jx N ψ‖^2) := by
  have hq : jz N * jy N + jy N * jz N =
      jy N*jz N + jy N*jz N - Complex.I • jx N := by
    rw [←(HybridCasimir.spin_algebra N).2.1]
    unfold jy
    abel
  have hy : ‖jy N (jz N ψ)‖ ≤ N/2 * ‖jz N ψ‖ :=
    ((jy N).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (transverse_norm N 1 0 (by norm_num)) (norm_nonneg _))
  have hh : ‖((jz N*jy N + jy N*jz N) : Op N) ψ‖ ≤ N*‖jz N ψ‖ + ‖jx N ψ‖ := by
    rw [hq]
    change ‖jy N (jz N ψ) + jy N (jz N ψ) - Complex.I • jx N ψ‖ ≤ _
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_I,one_mul]
    linarith only [norm_add_le (jy N (jz N ψ)) (jy N (jz N ψ)),hy]
  rw [torque h]
  change ‖((a:ℂ)*Complex.I) • ((jz N*jy N+jy N*jz N) ψ)‖^2 ≤ _
  rw [norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  calc
    _ ≤ a^2*(N*‖jz N ψ‖ + ‖jx N ψ‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _)
    _ ≤ _ := by
      linarith only [mul_nonneg (sq_nonneg a) (sq_nonneg (N*‖jz N ψ‖ - ‖jx N ψ‖))]


open GibbsSymmetry

theorem z_square (N : ℕ) (v : Space N) : expval ((jz N)^2) v = ‖jz N v‖^2 := by
  have h : (jz N).toLinearMap.IsSymmetric := by
    rw [←PathQuench.transverse_z]
    exact transverse_symmetric _ _
  exact Ward.expval_square h v

theorem axial_nonneg (H : Op N) (hH : H.toLinearMap.IsSymmetric) (β : ℝ) :
    0 ≤ gibbs H ((jz N)^2) β :=
  gibbs_lower_bound _ _ hH _ _ (fun v _ => by rw [z_square]; positivity)

/-- Large planar order and very small axial fluctuations require a
quadratic coefficient detectable across the whole range of charges. -/
theorem axial_lower (h : Rotational K) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    let H := system K a
    (1-2*β*a)*gibbs H (planar N) β ≤ 2*(1+2*β*a*N^2)*gibbs H ((jz N)^2) β := by
  let H := system K a
  have hx : (jx N).toLinearMap.IsSymmetric := jx_symmetric
  have hh := (HybridCasimir.spin_algebra N)
  have hxy : gibbs H ((jx N)^2) β = gibbs H ((jy N)^2) β :=
    equal_moments _ _ _ _ (charge h _) hh.2.2 hh.2.1 _
  change (1-2*β*a)*gibbs H (planar N) β ≤ 2*(1+2*β*a*N^2)*gibbs H ((jz N)^2) β
  rw [planar_twice H (charge h _)]
  rcases ha.eq_or_lt with hz|ha
  · have hs : H = K := by
      rw [show H = system K a from rfl,←hz]
      simp [system]
      apply ContinuousLinearMap.ext; intro v
      exact zero_smul ℂ ((jz N ^ 2) v)
    rw [hs,←hz,equal_moments K (jz N) (jx N) (jy N) h.y hh.2.1 hh.1]
    simp
  let B := ((2*a^2:ℝ):ℂ) • ((((N:ℝ)^2:ℝ):ℂ) • (jz N)^2 + (jx N)^2)
  have hb (v : Space N) (_ : ‖v‖=1) : ‖comm H (jx N) v‖^2 ≤ expval B v := by
    have he : expval ((jx N)^2) v = ‖jx N v‖^2 := Ward.expval_square hx v
    have he' (A D : Op N) : expval (A+D) v = expval A v + expval D v := by
      simp only [expval,add_apply,inner_add_right,Complex.add_re]
    unfold B
    rw [CollectiveTraces.expval_rsmul,he',CollectiveTraces.expval_rsmul,
      z_square,he]
    exact torque_norm h a v
  have hu := ThermalSumRule.gibbs_torque H (jx N) B (hermitian h _) hx hβ hb
  have hc : comm (jx N) (comm H (jx N)) = ((2*a:ℝ):ℂ) • ((jy N)^2-(jz N)^2) :=
    double h a
  unfold B at hu
  rw [hc,gibbs_smul,gibbs_sub,←hxy,gibbs_smul,gibbs_add,gibbs_smul] at hu
  apply (mul_le_mul_iff_of_pos_left ha).mp
  linarith only [hu]

theorem axial_lower_small (h : Rotational K) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hs : β*a ≤ 1/4) :
    let H := system K a
    gibbs H (planar N) β ≤ 4*(1+2*β*a*N^2)*gibbs H ((jz N)^2) β := by
  have hp : 0 ≤ gibbs (system K a) (planar N) β := by
    rw [planar_twice _ (charge h _)]
    have hx : (jx N).toLinearMap.IsSymmetric := jx_symmetric
    apply mul_nonneg (by norm_num)
    exact gibbs_lower_bound _ _ (hermitian h _) _ _ fun v _ =>
      (Ward.expval_square hx v).symm ▸ sq_nonneg _
  linarith only [axial_lower h ha hβ, mul_le_mul_of_nonneg_right hs hp]

end Squeezing.ChargeTorque
