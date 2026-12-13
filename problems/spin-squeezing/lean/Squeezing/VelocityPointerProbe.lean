module

public import Squeezing.VelocityPointerPacket

@[expose] public section

/-!
# Measuring the phase of a unitary

The discarded measurement is a mixture of unitary powers. For each
outcome the surviving vector approximately solves the eigenvalue equation,
with a uniform mean squared error bound that scales as inverse width squared.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N w : ℕ} [NeZero w] {U : Op N}

theorem unit_norm (hu : U ∈ unitary (Op N)) (v : Space N) : ‖U v‖ = ‖v‖ := by
  have he : star U * U = 1 := hu.1
  have hs := congrArg (fun T : Op N => (inner ℂ v (T v)).re) he
  simp only [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,one_apply_eq_self,norm_square] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

def orbit (U : Op N) (i : Fin (3*w)) := (packet i:ℂ) • U^i.val

def probe (U : Op N) (j : Fin (3*w)) := fourier (orbit U) j

theorem probe_channel (U T : Op N) (w : ℕ) [NeZero w] :
    ∑ j : Fin (3*w), star (probe U j)*T*probe U j =
      ∑ i : Fin (3*w), star (orbit U i)*T*orbit U i := channel _ _

omit [NeZero w] in
theorem orbit_sq (hu : U ∈ unitary (Op N)) (i : Fin (3*w)) (v : Space N) :
    ‖orbit U i v‖^2 = packet i^2 * ‖v‖^2 := by
  rw [orbit,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    unit_norm (pow_mem hu i.val),mul_pow,sq_abs]

theorem orbit_complete (hu : U ∈ unitary (Op N)) (w : ℕ) [NeZero w] :
    ∑ i : Fin (3*w), star (orbit U i)*orbit U i = 1 := by
  have h (i : Fin (3*w)) : star (orbit U i)*orbit U i =
      ((↑(packet i^2):ℂ) • (1 : Op N)) := by
    have hi : star (U^i.val) * U^i.val = 1 := (pow_mem hu i.val).1
    rw [orbit,star_const,mul_scalar,scalar_mul,smul_smul,Complex.star_def,Complex.conj_ofReal,
      hi,←sq,Complex.ofReal_pow]
  simp_rw [h]
  rw [←Finset.sum_smul,←Complex.ofReal_sum,packet_unit,Complex.ofReal_one,one_smul]

theorem probe_complete (hu : U ∈ unitary (Op N)) (w : ℕ) [NeZero w] :
    ∑ j : Fin (3*w), star (probe U j)*probe U j = 1 := by
  simpa only [mul_one,orbit_complete hu] using probe_channel U 1 w

theorem probe_norm (hu : U ∈ unitary (Op N)) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Fin (3*w), ‖probe U j v‖^2 = ‖v‖^2 := by
  rw [←square_total,probe_complete hu,one_apply_eq_self,norm_square]

theorem orbit_diff (U : Op N) (i : Fin (3*w)) :
    U*orbit U i - orbit U (i+1) =
      (↑(packet i - packet (i+1)):ℂ) • U^(i.val+1) := by
  rw [orbit,orbit,mul_scalar,←pow_succ',Complex.ofReal_sub,sub_smul (↑(packet i):ℂ) (↑(packet (i+1)):ℂ) (U^(i.val+1))]
  rcases next_cases i with h|⟨h,_⟩
  · rw [h]
  · rw [h,packet_start,Complex.ofReal_zero,zero_smul ℂ (U^(0 : Fin (3*w)).val),
      zero_smul ℂ (U^(i.val+1))]

theorem probe_variance (hu : U ∈ unitary (Op N)) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Fin (3*w), ‖(U*probe U j - star (phase j) • probe U j) v‖^2 ≤
      3/(w:ℝ)^2 * ‖v‖^2 := by
  simp only [probe,difference_energy,orbit_diff,smul_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,unit_norm (pow_mem hu _),mul_pow,sq_abs,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (packet_diff w) (sq_nonneg _)

theorem comm_eq (T B : Op N) : comm T B = T*B-B*T := rfl

omit [NeZero w] in
theorem probe_commute (T U : Op N) (j : Fin (3*w)) :
    comm T (probe U j) = fourier (fun i => comm T (orbit U i)) j := by
  simp only [comm_eq,probe,fourier,Finset.mul_sum,Finset.sum_mul,mul_scalar,scalar_mul,
    smul_sub,Finset.sum_sub_distrib]

theorem leibniz (T A B : Op N) : comm T (A*B) = A*comm T B + comm T A*B := by
  simp only [comm_eq,mul_sub,sub_mul,mul_assoc]
  abel

theorem comm_scalar (T B : Op N) (z : ℂ) : comm T (z • B) = z • comm T B := by
  rw [comm_eq,comm_eq,mul_scalar,scalar_mul,smul_sub]

theorem unit_product (A B : Op N) (ha : A ∈ unitary (Op N)) (hb : B ∈ unitary (Op N))
    (T : Op N) :
    ‖comm T (A*B)‖ ≤ ‖comm T B‖ + ‖comm T A‖ := by
  rw [leibniz]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans_eq ?_) ((norm_mul_le _ _).trans_eq ?_))
  · rw [CStarRing.norm_of_mem_unitary ha,one_mul]
  · rw [CStarRing.norm_of_mem_unitary hb,mul_one]

theorem unit_power (hu : U ∈ unitary (Op N)) (T : Op N) (i : ℕ) :
    ‖comm T (U^i)‖ ≤ i * ‖comm T U‖ := by
  induction i with
  | zero => simp only [comm_eq,pow_zero,mul_one,one_mul,sub_self,norm_zero,Nat.cast_zero,
      zero_mul,le_refl]
  | succ i ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
    exact (unit_product _ _ hu (pow_mem hu i) T).trans (add_le_add_left ih _)

theorem probe_backaction (hu : U ∈ unitary (Op N)) (T : Op N) (w : ℕ) [NeZero w]
    (v : Space N) : ∑ j : Fin (3*w), ‖comm T (probe U j) v‖^2 ≤
      (3*w*‖comm T U‖)^2 * ‖v‖^2 := by
  simp only [probe_commute,parseval,orbit,comm_scalar,smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  conv_rhs => rw [←one_mul ((3:ℝ)^2 * (w:ℝ)^2 * ‖comm T U‖^2),←packet_unit w]
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  conv_rhs => rw [mul_assoc (packet i^2)]; arg 2; rw [←mul_pow,←mul_pow,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine ((comm T (U^i.val)).le_opNorm _).trans ?_
  have hi : (i.val:ℝ) ≤ 3 * (w:ℝ) := by exact_mod_cast i.isLt.le
  exact mul_le_mul_of_nonneg_right ((unit_power hu T i.val).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _)

end Squeezing.Velocity.Pointer
