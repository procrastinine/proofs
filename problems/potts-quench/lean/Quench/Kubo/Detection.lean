module

public import Quench.Kubo.Evolution

/-!
# A local real-time detector

Conjugating the state by the unbiased time evolution leaves its Gibbs
matrix unchanged. Global colour symmetry then implies zero expectation
for every centred one-site spin.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open scoped Matrix.Norms.Operator

theorem heat_invariant (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (β : ℝ) :
    ColourInvariant (heatMatrix C n β) := by
  intro e a b
  have h₁ : Commute (relabel (Fin n) e) (H (finRotate n)) := by
    ext x y
    rw [relabel_mul, mul_relabel]
    simp [H,recolour,δ,funext_iff,Equiv.symm_apply_eq,Equiv.eq_symm_apply]
  have h₂ : Commute (relabel (Fin n) e) (heatMatrix C n β) :=
    ((((Commute.one_right _).smul_right _).sub_right h₁).smul_right _).exp_right
  have h := congrArg (fun M => M (e ∘ a) b) h₂.eq.symm
  rw [mul_relabel,relabel_mul,show e.symm ∘ e ∘ a = a by funext i; simp] at h
  exact h

theorem unitary_heat (t β : ℝ) :
    unitary C n t * (heatMatrix C n β).map Complex.ofReal * unitary C n (-t) =
      (heatMatrix C n β).map Complex.ofReal := by
  obtain ⟨S,h,_⟩ := RowSpectrum.exists_orthonormal C n (Equiv.refl C)
  apply Matrix.mulVec_injective
  funext x
  rw [← h.resolve x, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul,← Matrix.mulVec_mulVec,unitary_action,
    Matrix.mulVec_smul,← Matrix.mulVec_mulVec,heat_action,Matrix.mulVec_smul,unitary_action]
  have he : Complex.exp (-Complex.I * ↑(-t) * ↑(S.line i).energy) *
      ((Real.exp (β * theta (S.line i)) : ℂ) * Complex.exp (-Complex.I * t * (S.line i).energy)) =
      Real.exp (β * theta (S.line i)) := by
    rw [mul_left_comm,← Complex.exp_add,Complex.ofReal_neg]
    ring_nf
    simp
  simp only [mul_assoc] at he
  simp only [smul_smul,mul_assoc,he]

variable [NeZero n]

/-- The spin at the origin after evolution under the unbiased Hamiltonian.
It acts on unnormalized real density matrices. -/
def observe (f : C → ℝ) (t : ℝ) : Matrix X X ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (trace ((Twist.site 0 f).map Complex.ofReal * unitary C n t *
        M.map Complex.ofReal * unitary C n (-t))).re
      map_add' := by
        intro M N
        have he : (M+N).map Complex.ofReal = M.map Complex.ofReal + N.map Complex.ofReal := by
          ext; simp
        rw [he, Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
      map_smul' := by
        intro r M
        have he : (r • M).map Complex.ofReal = (r:ℂ) • M.map Complex.ofReal := by
          ext; simp
        rw [he, Matrix.mul_smul, Matrix.smul_mul, trace_smul]
        simp }

omit [Nonempty C] in
theorem observe_apply (f : C → ℝ) (t : ℝ) (M : Matrix X X ℝ) :
    observe f t M = (trace ((Twist.site 0 f).map Complex.ofReal * unitary C n t *
      M.map Complex.ofReal * unitary C n (-t))).re := rfl

theorem centred (hf : ∑ i, f i = 0) (t β : ℝ) :
    observe f t (heatMatrix C n β) = 0 := by
  rw [observe_apply, Matrix.mul_assoc _ (unitary _ _ _),Matrix.mul_assoc,
    unitary_heat]
  change (trace ((Twist.site 0 f).map Complex.ofRealHom *
    (heatMatrix C n β).map Complex.ofRealHom)).re = 0
  rw [← Matrix.map_mul]
  have h (A : Matrix X X ℝ) : (trace (A.map Complex.ofRealHom)).re = trace A := by
    simp [trace]
  rw [h]
  exact (heat_invariant C n β).centred hf (0 : Fin n)

end Quench.Potts.Kubo
end
