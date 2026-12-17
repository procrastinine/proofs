import Kpz.ThermalState.Layers
import Kpz.Singlet.Evolve

/-!
# Real-time propagation through interaction layers

The Duhamel identity used for imaginary time also holds for skew
generators. Unitarity removes any dependence on the size of the
interior Hamiltonian. The cost of one more layer is bounded by its
norm and the preceding truncation error.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Topology Kpz.Singlet
open scoped Matrix.Norms.L2Operator Interval

namespace Kpz.ThermalState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H G A : Matrix ι ι ℂ} {K t : ℝ}

theorem evo_imaginary (H A : Matrix ι ι ℂ) (t : ℝ) :
    imaginary (Complex.I • H) t A = evo H t A := by
  simp only [imaginary,weight,neg_smul,smul_neg,neg_neg,evo,expI]

theorem opnorm_evo (hh : Hᴴ = H) (t : ℝ) (A : Matrix ι ι ℂ) :
    ‖evo H t A‖ = ‖A‖ := by
  have hu (u) : expI H u ∈ unitary (Matrix ι ι ℂ) := by
    constructor <;> rw [star_eq_conjTranspose,expI_conjTranspose hh]
    · exact expI_neg_mul H u
    exact expI_mul_neg H u
  exact (CStarRing.norm_mul_coe_unitary (expI H t * A) ⟨_,hu (-t)⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨_,hu t⟩ A)

theorem evo_step (hh : Hᴴ = H) (ht : 0 ≤ t) (hK : 0 < K)
    (hHG : 2 * ‖G-H‖ ≤ K) {B : ℝ → Matrix ι ι ℂ}
    (hB : ∀ u, Commute (G-H) (B u)) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ u, 0 ≤ u → ‖evo G u A - B u‖ ≤ D * Real.exp (2*K*u)) :
    ‖evo G t A - evo H t A‖ ≤ D/2 * Real.exp (2*K*t) := by
  rw [← evo_imaginary,← evo_imaginary,imaginary_difference]
  have hi : IntervalIntegrable (fun u => (K*D) * Real.exp (2*K*u)) volume 0 t :=
    (by fun_prop : Continuous (fun u : ℝ => (K*D) * Real.exp (2*K*u))).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ hi).trans ?_
  swap
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.exp (by positivity : 2*K ≠ 0),
      integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
    calc
      _ = D/2*(Real.exp (2*K*t)-1) := by field_simp
      _ ≤ _ := by gcongr; exact sub_le_self _ one_pos.le
  refine ae_of_all _ (fun u hu => ?_)
  rw [evo_imaginary,opnorm_evo hh]
  have hc : Commute (Complex.I • G - Complex.I • H) (B u) := by
    rw [← smul_sub]
    exact (hB u).smul_left _
  refine (norm_changeSource_le _ _ _ _ _ hc).trans ?_
  rw [← smul_sub,norm_smul,Complex.norm_I,one_mul,evo_imaginary,mul_assoc K D]
  exact mul_le_mul hHG (hb u hu.1.le) (norm_nonneg _) hK.le

namespace Layers

variable {H : ℕ → Matrix ι ι ℂ} (L : Layers H A K)
include L

theorem real_step (hh : ∀ n, (H n)ᴴ = H n) (hk : 0 < K) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖evo (H n) t A - evo (H (n+1)) t A‖ ≤
       ‖A‖ * (1/2:ℝ)^(n+1) * Real.exp (2*K*t) := by
  induction n generalizing t with
  | zero =>
    rw [pow_one,mul_one_div]
    refine evo_step (hh _) ht hk (L.step 0) (B:=fun _ => 0)
      (fun _ => Commute.zero_right _) (norm_nonneg _) ?_
    intro u hu
    rw [sub_zero,opnorm_evo (hh _)]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
  | succ n ih =>
    rw [pow_succ,← mul_assoc ‖A‖,mul_one_div]
    refine evo_step (hh _) ht hk (L.step _) (B:=fun u => evo (H n) u A) ?_
      (by positivity) ?_
    · intro u
      exact (((commute_expI (L.inner n) u).symm.mul_right (L.outer n)).mul_right
        (commute_expI (L.inner n) (-u)).symm)
    intro u hu
    rw [norm_sub_rev]
    exact ih hu

theorem real_tail (hh : ∀ n, (H n)ᴴ = H n) (hk : 0 < K)
    {m n : ℕ} (hm : m ≤ n) (ht : 0 ≤ t) :
    ‖evo (H n) t A - evo (H m) t A‖ ≤ ‖A‖ * (1/2:ℝ)^m * Real.exp (2*K*t) := by
  have h : ‖evo (H m) t A - evo (H n) t A‖ ≤
      ‖A‖ * ((1/2:ℝ)^m - (1/2:ℝ)^n) * Real.exp (2*K*t) := by
    induction n, hm using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (evo (H n) t A) _).trans
        ((add_le_add ih (L.real_step hh hk n ht)).trans_eq ?_)
      rw [pow_succ]
      ring
  rw [norm_sub_rev]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (norm_nonneg _)) (by positivity))

end Layers
end Kpz.ThermalState
