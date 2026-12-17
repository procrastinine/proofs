import Kpz.ThermalCurrent.VertexGrade

/-!
# Approximating a parity gate by a spin rotation

After extraction of one global phase, an integer grade gives
precisely the sign of a rotation through π times that grade.
A perturbation of a grade therefore costs at most π times its
absolute value in operator norm.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {J : Type*} [Fintype J] {S : PairSpectrum A V J}
    {g : J → ℕ} {R : Gate α d} {σ B : ℝ} {L : ℕ}

def halfTurn (x : ℝ) := Complex.exp ((Real.pi:ℂ) * Complex.I * x)

theorem halfTurn_add (x y : ℝ) : halfTurn (x+y) = halfTurn x * halfTurn y := by
  rw [halfTurn,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem halfTurn_norm (x : ℝ) : ‖halfTurn x‖ = 1 := by
  rw [halfTurn,mul_right_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

theorem halfTurn_grade (k : ℕ) : halfTurn (-(k:ℝ)) = (-1:ℂ)^k := by
  rw [halfTurn,Complex.ofReal_neg,Complex.ofReal_natCast,mul_neg,mul_comm _ (k:ℂ),
    Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_pi_mul_I,← inv_pow,inv_neg,inv_one]

theorem halfTurn_diff (x : ℝ) : ‖1 - halfTurn x‖ ≤ Real.pi * |x| := by
  rw [norm_sub_rev,halfTurn,mul_comm (Real.pi:ℂ),mul_assoc,← Complex.ofReal_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos])

theorem halfTurn_error (x₀ x : ℝ) (k : ℕ) :
    ‖Complex.I * (-1:ℂ)^k - (Complex.I * halfTurn (-x₀)) * halfTurn x‖ ≤
      Real.pi * |x - (x₀ - (k:ℝ))| := by
  rw [mul_assoc,← halfTurn_add,show -x₀+x = -(k:ℝ) + (x - (x₀ - (k:ℝ))) by ring,
    halfTurn_add,halfTurn_grade,← mul_assoc,← mul_one (Complex.I * (-1:ℂ)^k)]
  have he (z w : ℂ) : z * 1 - z * 1 * w = z * (1-w) := by ring
  rw [he,norm_mul,norm_mul,Complex.norm_I,norm_pow,norm_neg,norm_one,one_pow,one_mul,one_mul]
  exact halfTurn_diff _

theorem GradeClusters.approx (h : GradeClusters S g R σ B L)
    (hB : 0 ≤ B) (hσ : 0 < σ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖R.R - z • Turn.flow (((Real.pi:ℂ) * Complex.I) • scaledPair A V σ) 1‖ ≤
        Real.pi * B / σ := by
  obtain ⟨x₀,hx⟩ := h.cluster
  refine ⟨Complex.I * halfTurn (-x₀),by rw [norm_mul,Complex.norm_I,halfTurn_norm,mul_one],?_⟩
  have hp : R.R = spectralHom S (fun j => Complex.I * (-1:ℂ)^g j) := h.parity
  rw [Turn.flow_one,← spectral_scaled S,← map_smul,← spectral_exp,
    ← map_smul,hp,← map_sub]
  refine spectral_norm S (by positivity) fun j => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact (halfTurn_error x₀ (S.x j / σ) (g j)).trans
    ((mul_le_mul_of_nonneg_left (hx j) Real.pi_pos.le).trans_eq (mul_div_assoc _ _ _).symm)

end Sparse
end Kpz.ThermalCurrent
