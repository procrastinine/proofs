module

public import Mbl.Sun.Stability
public import Mbl.Sun.Infinite
public import Mbl.Memory.Protection

/-!
# A change of the trace autocorrelation on adding a spin

Without the new interaction, the field of the last spin has no effect
on the earlier observable. The normalized Hilbert–Schmidt size of the
interaction thus controls the change independently of the new field.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Mbl.Memory Complex
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Z : Matrix ι ι ℂ} {W : Matrix (ι × Bool) (ι × Bool) ℂ}

lemma extend_propagator (H : Matrix ι ι ℂ) (t : ℝ) :
    propagator (extend H) t = extend (propagator H t) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [propagator, extend, kronecker_one, ← blockDiagonal_smul, ← blockDiagonal_smul,
    exp_blockDiagonal, extend, kronecker_one]
  congr 1
  funext s
  rw [Pi.coe_exp]
  rfl

theorem uncoupled_corr (H Z : Matrix ι ι ℂ) (h t : ℝ) :
    corr (extend H + (h : ℂ) • spin ι) (extend Z) t = corr H Z t := by
  have hs : ((h : ℂ) • spin ι).IsHermitian :=
    spin_hermitian.smul (show IsSelfAdjoint (h : ℂ) by simp [IsSelfAdjoint])
  rw [corr, orbit_add ((spin_commute H).symm.smul_right _),
    orbit_eq_of_commute hs.isSelfAdjoint ((spin_commute Z).smul_left _),
    orbit, mixedOrbit, extend_propagator, extend_star,
    ← extend_mul, ← extend_mul, ← extend_mul, extend, trace_kronecker, corr, orbit, mixedOrbit]
  simp only [trace_one, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, mul_re, re_ofNat, im_ofNat, mul_zero, sub_zero]
  ring

variable [Nonempty ι]

theorem step_dist (hH : H.IsHermitian) (hZ : Z.IsHermitian)
    (hZZ : Z * Z = 1) (hW : Reverses W) (h t : ℝ) :
    dist (corr H Z t) (corr (grow H W h) (extend Z) t) ≤ 2 * |t| * Real.sqrt (hsSq W) := by
  have hK := (extend_hermitian hH).add
    (spin_hermitian.smul (show IsSelfAdjoint (h : ℂ) by simp [IsSelfAdjoint]))
  rw [← uncoupled_corr H Z h t, dist_comm]
  refine (corr_stability (grow_hermitian hH hW h) hK (extend_hermitian hZ)
    (by rw [← extend_mul, hZZ, extend_one]) t).trans_eq ?_
  rw [show grow H W h - (extend H + (h : ℂ) • spin ι) = W by unfold grow; abel]

namespace Sequence.Chain

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (C : Chain κ)

/-- Normalized Hilbert–Schmidt norm of the added interaction. -/
def increment (n : ℕ) (ω : ℕ → ℝ) := Real.sqrt (hsSq (C.W n (take n ω)))

omit [Nonempty κ] in
lemma increment_nonneg (n : ℕ) (ω : ℕ → ℝ) : 0 ≤ C.increment n ω :=
  Real.sqrt_nonneg _

theorem amplitude_dist (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    dist (C.amplitude n ω t) (C.amplitude (n+1) ω t) ≤ 2 * |t| * C.increment n ω :=
  step_dist ((C.run n).herm (take n ω)) (C.run n).sign (C.run n).square
    (C.reversing n (take n ω)) (ω (n+1)) t

end Sequence.Chain

end Mbl.Sun
