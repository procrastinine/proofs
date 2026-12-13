module

public import Squeezing.FieldGround
public import Squeezing.HybridCasimir

@[expose] public section

/-!
# A ground-state squeezing theorem on the full qubit space

The variational estimates apply to every charge-conserving Hamiltonian.
The charge algebra itself supplies the sign symmetry and the exact field
commutator. The readout is a unit vector perpendicular to the actual mean.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators FieldRotation Exchange
open scoped InnerProductSpace

variable {N : ℕ}

theorem x_symmetric (N : ℕ) : (jx N).toLinearMap.IsSymmetric :=
  fun v w => jx_symmetric v w

theorem z_symmetric (N : ℕ) : (jz N).toLinearMap.IsSymmetric := by
  rw [← PathQuench.transverse_z]
  exact fun v w => transverse_symmetric 0 1 v w

theorem rotate_flow (θ : ℝ) (v : Space N) :
    Protection.schrodinger (jz N) θ v = rot θ v := by
  apply PiLp.ext
  intro x
  refine (Protection.diagonal_coordinate (jz N) (EuclideanSpace.proj x) (∑ i, z x i)
    (fun _ => rfl) v θ).trans ?_
  change Complex.exp ((θ : ℂ) * (-Complex.I * ∑ i, z x i)) * v x =
    Complex.exp ((-(θ : ℂ) * Complex.I) * ∑ i, z x i) * v x
  congr 2
  ring

theorem charge_rotation {H : Op N} (hc : Commute H (jz N)) (θ : ℝ) (v : Space N) :
    H (rot θ v) = rot θ (H v) := by
  let G := Protection.generator (jz N)
  let A := H.restrictScalars ℝ
  have h (w : Space N) : A (G w) = G (A w) := by
    have he : H (jz N w) = jz N (H w) := congrArg (fun B : Op N => B w) hc.eq
    change H ((-Complex.I) • jz N w) = (-Complex.I) • jz N (H w)
    rw [map_smul, he]
  rw [← rotate_flow, ← rotate_flow]
  exact Protection.flow_intertwines G G A h v θ

theorem x_flip (v : Space N) : jx N (rot Real.pi v) = -rot Real.pi (jx N v) := by
  have h := spin_rotate Real.pi 1 0 0 v
  have ht (y : Space N) : transverse N 0 0 y = 0 := by
    rw [HybridCasimir.transverse_split]
    change ((0 : ℝ) : ℂ) • transverse N 1 0 y + ((0 : ℝ) : ℂ) • jz N y = 0
    simp
  simp only [Real.cos_pi, Real.sin_pi, mul_one, mul_zero, add_zero, sub_zero, spin,
    add_apply, smul_apply, ht, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_smul, one_smul] at h
  exact neg_eq_iff_eq_neg.mp h

theorem spin_sign {H : Op N} (hc : Commute H (jz N)) : SignSymmetry H (jx N) := by
  intro v
  refine ⟨rot Real.pi v, ?_, ?_, ?_⟩
  · rw [← norm_square, ← norm_square v, rot_inner]
  · rw [expval, charge_rotation hc, rot_inner]
    rfl
  · rw [expval, x_flip, inner_neg_right, rot_inner, Complex.neg_re]
    rfl

theorem spin_frequency (N : ℕ) : comm (jz N) (comm (jz N) (jx N)) = jx N := by
  let Y := transverse N 1 0
  obtain ⟨_, h₁, h₂⟩ := HybridCasimir.spin_algebra N
  have hx : comm (jz N) (jx N) = Complex.I • Y := h₂
  have hy : comm (jz N) Y = -(Complex.I • jx N) := by
    change jz N * Y - Y * jz N = _
    rw [← neg_sub, ← h₁]
  rw [hx]
  have hz : comm (jz N) (Complex.I • Y) = Complex.I • comm (jz N) Y := by
    apply ContinuousLinearMap.ext
    intro v
    change jz N (Complex.I • Y v) - Complex.I • Y (jz N v) =
      Complex.I • (jz N (Y v) - Y (jz N v))
    rw [map_smul, smul_sub]
  rw [hz, hy, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- The second moment is evaluated on the same state as the extensive mean.
The third component of the actual mean vanishes, which makes the charge
itself an admissible unit readout axis. -/
theorem axial_witness {ψ : Space N} {q : ℝ} (hq : 0 ≤ q)
    (hx : 0 < expval (jx N) ψ) (hz : expval (jz N) ψ = 0)
    (hv : (N:ℝ)*variance (jz N) ψ ≤ q*(expval (jx N) ψ)^2) :
    Conjecture.squeezeWitness ψ q := by
  unfold Conjecture.squeezeWitness
  dsimp only
  refine ⟨by positivity, 0, 0, 1, by norm_num, by simp [hz], ?_⟩
  have hA : ((0:ℝ):ℂ) • jx N + transverse N 0 1 = jz N := by
    apply ContinuousLinearMap.ext
    intro v
    change ((0 : ℝ) : ℂ) • jx N v + transverse N 0 1 v = jz N v
    simp [PathQuench.transverse_z]
  rw [hA]
  apply hv.trans
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (expval (Conjecture.jy N) ψ)]) hq

theorem cost_bound {N V M m χ h q : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hM : m*N ≤ M) (hq : 0 ≤ q)
    (hcost : χ*h ≤ 4*m^3*q^2) (hv : 4*V^2 ≤ (χ*N)*h*M) :
    N*V ≤ q*M^2 := by
  have hp : 0 < M := (mul_pos hm hN).trans_le hM
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hv (sq_nonneg N)
  have h2 := mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ N^3*M)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM 3)
    (by positivity : 0 ≤ q^2*M)
  linarith only [h1, h2, h3]

/-- At positive field, planar long-range order at zero field and a bound
χ for the axial susceptibility per site give squared Wineland parameter
at most the square root of χ h / (4 m³), where m is an explicit lower
bound on the mean spin per site. -/
theorem ordered_squeezing {H : Op N} {E₀ E h a b K χ : ℝ} {v ψ : Space N}
    (hc : Commute H (jz N))
    (g₀ : Ground H E₀ v) (g : Ground (field H (jx N) h) E ψ)
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hscale : 1 ≤ h*(N : ℝ)^2)
    (hsmall : b*K ≤ 2*a)
    (horder : a*(N : ℝ)^2 ≤ ‖jx N v‖^2)
    (hcost : expval (comm (jx N) (comm H (jx N))) v ≤ K*N)
    (hsus : SusceptibilityBound (field H (jx N) h) (jz N) E (χ*N)) :
    let m := fraction a b
    m*N ≤ expval (jx N) ψ ∧
    expval (jz N) ψ = 0 ∧ 4*‖jz N ψ‖^4 ≤ χ*N*h*expval (jx N) ψ ∧
    Conjecture.squeezeWitness ψ (Real.sqrt (χ*h/(4*m^3))) := by
  let m := fraction a b
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : 0 < m := fraction_pos ha hb
  have hx := magnetization (spin_sign hc) (x_symmetric N) g₀ g hn ha hb hscale hsmall
    horder hcost
  obtain ⟨hz, hv, hq⟩ := field_noise hc (spin_frequency N) (z_symmetric N) g hsus
  refine ⟨hx, hz, hq, axial_witness (Real.sqrt_nonneg _) ((mul_pos hm hn).trans_le hx) hz ?_⟩
  rw [hv]
  refine cost_bound (χ := χ) (h := h) hn hm hx (Real.sqrt_nonneg _) ?_ ?_
  · change χ*h ≤ 4*m^3*(Real.sqrt (χ*h/(4*m^3)))^2
    rw [mul_comm (4*m^3)]
    rw [Real.sq_sqrt']
    exact (div_le_iff₀ (by positivity : 0 < 4*m^3)).mp (le_max_left _ _)
  · rw [← pow_mul]
    exact hq

end Squeezing.FieldGround
