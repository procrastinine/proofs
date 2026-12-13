module

public import Squeezing.FieldGroundQuadratic

@[expose] public section

/-!
# Exact central sectors and the small-field response

All charges of a fixed qubit space agree modulo one. A ground vector
with central charge therefore remains a ground vector after adding a
positive quadratic penalty. The paired trial argument now gives an
explicit contrast estimate at any positive field.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridGibbs Exchange
  HybridCasimir ChargeTorque Conjecture

variable {N : ℕ} {K : Op N} {a E e q r A b : ℝ} {g ψ : Space N}

theorem charge_difference (x y : Config N) :
    ∃ n : ℤ, SpinBath.bathCharge x / 2 - SpinBath.bathCharge y / 2 = (n : ℝ) := by
  let f (i : Fin N) : ℤ := (if x i then 1 else 0) - (if y i then 1 else 0)
  refine ⟨∑ i, f i, ?_⟩
  unfold SpinBath.bathCharge
  rw [Finset.sum_div, Finset.sum_div, ←Finset.sum_sub_distrib, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> norm_num [f, hx, hy]

theorem actual_charge (hg : jz N g = (q : ℂ) • g) (hu : ‖g‖ = 1) :
    ∃ y : Config N, SpinBath.bathCharge y / 2 = q := by
  have existsNonzero : ∃ y, g y ≠ 0 := by
    by_contra! h
    have hz : g = 0 := PiLp.ext h
    rw [hz, norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨y,hy⟩ := existsNonzero
  have h : (∑ i,z y i) * g y = (q : ℂ) * g y := congrArg (fun w : Space N => w y) hg
  rw [ChainPhase.z_sum] at h
  refine ⟨y, Complex.ofReal_injective ?_⟩
  push_cast
  exact mul_right_cancel₀ hy h

theorem central_minimum (hg : jz N g = (q : ℂ) • g) (hu : ‖g‖ = 1)
    (hq : |q| ≤ 1/2) (w : Space N) : q^2*‖w‖^2 ≤ ‖jz N w‖^2 := by
  obtain ⟨y,hy⟩ := actual_charge hg hu
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  obtain ⟨n,hn⟩ := charge_difference x y
  rw [hy] at hn
  have hq' : q^2 ≤ (SpinBath.bathCharge x / 2)^2 := by
    rw [show SpinBath.bathCharge x / 2 = q+n by linarith]
    obtain ⟨hl,hr⟩ := abs_le.mp hq
    rcases lt_trichotomy n 0 with h | h | h
    · have hn : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
    · norm_num [h]
    · have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
  change q^2*‖w x‖^2 ≤ ‖(∑ i,z x i) * w x‖^2
  rw [ChainPhase.z_sum, ←Complex.ofReal_ofNat, ←Complex.ofReal_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right hq' (sq_nonneg _)

theorem central_hamiltonian (hk : Rotational K) (g₀ : Ground K E g)
    (hg : jz N g = (q : ℂ) • g) (hq : |q| ≤ 1/2) (ha : 0 ≤ a) :
    Ground (system K a) (E + a*q^2) g := by
  refine ⟨ChargeTorque.hermitian hk a, g₀.unit, ?_, ?_⟩
  · change K g + (a:ℂ) • jz N (jz N g) = _
    rw [g₀.eigen, hg, map_smul, hg, smul_smul, smul_smul, ←add_smul]
    push_cast
    rw [sq, mul_assoc]
  · intro w
    rw [system_energy]
    linarith only [g₀.minimum w,
      mul_le_mul_of_nonneg_left (central_minimum hg g₀.unit hq w) ha]

theorem central_double (hk : Rotational K) (a : ℝ) (hg : jz N g = (q : ℂ) • g)
    (hu : ‖g‖ = 1) :
    expval (comm (jx N) (comm (system K a) (jx N))) g =
      2*a*(‖jx N g‖^2-q^2) := by
  rw [ChargeTorque.double hk]
  change (inner ℂ g (((2*a:ℝ):ℂ) • (((jy N)^2) g - ((jz N)^2) g))).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re]
  have hy : expval ((jy N)^2) g = ‖transverse N 1 0 g‖^2 :=
    expval_square (show (jy N).toLinearMap.IsSymmetric from fun u v => transverse_symmetric 1 0 u v) g
  change 2*a*(expval ((jy N)^2) g - expval ((jz N)^2) g) = _
  rw [hy, equal_planar hg, z_square, hg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    hu, mul_one, sq_abs]

/-- A comparison with a central charge state bounds the entire axial
second moment by the actual induced polarization and the minimal charge. -/
theorem central_axial (hk : Rotational K) (g₀ : Ground K E g)
    (hg : jz N g = (q : ℂ) • g) (hq : |q| ≤ 1/2)
    (gs : Ground (scaledField (system K a) a A) e ψ)
    (hn : 0 < (N : ℝ)) (ha : 0 < a) :
    (N:ℝ)*‖jz N ψ‖^2 ≤ N*q^2 + A*expval (jx N) ψ := by
  have hs := scaled_comparison gs g₀.unit E
  rw [(central_hamiltonian hk g₀ hg hq ha.le).mean] at hs
  have hz : expval (jx N) g = 0 := congrArg Complex.re
    (charge_orthogonal hg (Commute.one_left _))
  rw [hz, sub_zero] at hs
  have hv := g₀.minimum ψ
  rw [gs.unit, one_pow, mul_one] at hv
  field_simp at hs
  apply (mul_le_mul_iff_of_pos_left ha).mp
  linarith only [hs, mul_le_mul_of_nonneg_left hv hn.le]

/-- The ratio A of field energy across the volume to charge penalty
may be any positive real. The lower bound for the magnetization uses
a trial parameter b no larger than A. -/
theorem central_response (hk : Rotational K) (g₀ : Ground K E g)
    (hg : jz N g = (q : ℂ) • g) (hq : |q| ≤ 1/2)
    (gs : Ground (scaledField (system K a) a A) e ψ)
    (hn : 0 < (N : ℝ)) (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hbA : b ≤ A)
    (ho : r*(N:ℝ)^2 ≤ ‖jx N g‖^2) :
    fraction r b * N ≤ expval (jx N) ψ ∧ ‖jz N ψ‖^2 ≤ q^2 + A/2 := by
  let h := A*a/(N:ℝ)
  let s := b/(N:ℝ)
  let X := ‖jx N g‖^2
  let M := expval (jx N) ψ
  have hA := hb.trans_le hbA
  have hp : 0 < h := by dsimp [h]; positivity
  have hX : 0 < X := (by positivity : 0 < r*(N:ℝ)^2).trans_le ho
  have h₀ := central_hamiltonian hk g₀ hg hq ha.le
  have ht := field_gain (spin_sign (ChargeTorque.charge hk a)) (x_symmetric N) h₀ gs (b/N)
  rw [central_double hk a hg g₀.unit] at ht
  change 2*h*s*X ≤ h*M*(1+s^2*X) + s^2 * (2*a*(X-q^2))/2 at ht
  have hcost : s^2 * (2*a*(X-q^2))/2 ≤ h*s*X := by
    have hs : 0 < s := by dsimp [s]; positivity
    have hh : s*a ≤ h := by
      unfold s h
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbA ha.le) hn.le
    linarith only [mul_le_mul_of_nonneg_right hh (mul_pos hs hX).le,
      mul_nonneg (mul_nonneg (sq_nonneg s) ha.le) (sq_nonneg q)]
  constructor
  · have hmain : s*X ≤ M*(1+s^2*X) := by
      apply (mul_le_mul_iff_of_pos_left hp).mp
      linarith only [ht,hcost]
    apply le_trans _ ((div_le_iff₀ (by positivity : 0 < 1+s^2*X)).2 hmain)
    rw [fraction, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    change r*(N:ℝ)^2 ≤ X at ho
    dsimp only [s]
    field_simp
    linarith only [ho]
  · apply (mul_le_mul_iff_of_pos_left hn).mp
    linarith only [central_axial hk g₀ hg hq gs hn ha,
      mul_le_mul_of_nonneg_left (abs_le.mp (mean_magnitude ψ gs.unit)).2 hA.le]

/-- For arbitrary fixed fields in these units both the contrast and the
inverse-volume coefficient are explicit. -/
theorem central_witness (hk : Rotational K) (g₀ : Ground K E g)
    (hg : jz N g = (q : ℂ) • g) (hq : |q| ≤ 1/2)
    (gs : Ground (scaledField (system K a) a A) e ψ)
    (hn : 0 < (N : ℝ)) (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hbA : b ≤ A)
    (ho : r*(N:ℝ)^2 ≤ ‖jx N g‖^2) :
    fraction r b * N ≤ expval (jx N) ψ ∧ ‖jz N ψ‖^2 ≤ 1/4 + A/2 ∧
    squeezeWitness ψ (tiltCost (fraction r b) (Real.sqrt (1/4+A/2))/N) := by
  obtain ⟨hx,hz⟩ := central_response hk g₀ hg hq gs hn ha hr hb hbA ho
  have hz' : ‖jz N ψ‖^2 ≤ 1/4+A/2 := by nlinarith [abs_nonneg q, sq_abs q]
  exact ⟨hx,hz',tilted_witness hn (fraction_pos hr hb) gs.unit hx (Real.le_sqrt_of_sq_le hz')⟩

end Squeezing.FieldGround
