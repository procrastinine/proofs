import Kpz.Experiment.CountingMomentsDynamics
import Kpz.Experiment.MeasurementVariance

/-! Uniform fourth moments of the two-measurement transfer at fixed observation time. -/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology
namespace Kpz.Experiment

open Kpz.CurrentBound
open Kpz.Lax
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem integrable_chargeLaw {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (V : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    Integrable f (chargeLaw hA V) := by
  unfold chargeLaw twoLaw
  exact integrable_finsetSum_measure.mpr fun p _ => (integrable_dirac (by finiteness)).smul_measure (by finiteness)

private lemma commutator_entry (V : Matrix ι ι ℂ) (Q : ι → ℝ) (y x : ι) :
    chargeCom (diagonal (fun i => (Q i:ℂ))) V y x = ((Q y:ℂ)-Q x)*V y x := by
  simp only [chargeCom,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]; ring

private theorem twoLaw_fourth (V : Matrix ι ι ℂ) (Q : ι → ℝ) :
    let A := Matrix.diagonal (fun x => (Q x : ℂ))
    let B := chargeCom A (chargeCom A V)
    ∫ j, j^4 ∂twoLaw V Q = (trace (Bᴴ*B)).re / Fintype.card ι := by
  dsimp only
  rw [integral_twoLaw,trace_adjoint_mul_re,Finset.sum_div]; apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro y _
  simp only [twoWeight,smul_eq_mul,commutator_entry,←Complex.ofReal_sub,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

/-- Fourth moment in any basis, including degenerate charge eigenspaces. -/
theorem chargeLaw_fourth {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (V : Matrix ι ι ℂ) :
    let B := chargeCom A (chargeCom A V)
    ∫ j, j^4 ∂chargeLaw hA V = (trace (Bᴴ*B)).re / Fintype.card ι := by
  let f := inChargeBasis hA
  let B := chargeCom A (chargeCom A V)
  have he (X : Matrix ι ι ℂ) : chargeCom (f A) (f X) = f (chargeCom A X) := by simp [chargeCom]
  rw [chargeLaw,twoLaw_fourth]
  dsimp only
  rw [←inChargeBasis_charge]
  change _ = (trace (Bᴴ*B)).re / (Fintype.card ι:ℝ)
  change (trace ((chargeCom (f A) (chargeCom (f A) (f V)))ᴴ * (chargeCom (f A) (chargeCom (f A) (f V))))).re / _ = _
  simp only [he]
  change (trace (star (f B)*f B)).re / _ = _
  rw [←map_star,←map_mul,inChargeBasis_trace]; rfl

private lemma trace_square_opNorm (B : Matrix ι ι ℂ) :
    (trace (Bᴴ*B)).re /(Fintype.card ι:ℝ) ≤ ‖B‖^2 := by
  have hc (x : ι) : ∑ y, Complex.normSq (B y x) ≤ ‖B‖^2 := by
    let e := EuclideanSpace.single x (1:ℂ)
    let v := (EuclideanSpace.equiv ι ℂ).symm (B *ᵥ e)
    have h := B.l2_opNorm_mulVec e
    have hn : ‖e‖ = 1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
    rw [hn,mul_one] at h
    have hv (y : ι) : v y=B y x := by
      change (B *ᵥ Pi.single x 1) y = _; simp
    have h₂ := pow_le_pow_left₀ (norm_nonneg v) h 2
    change ‖v‖^2 ≤ _ at h₂
    simpa only [EuclideanSpace.norm_sq_eq,hv,Complex.sq_norm] using h₂
  rw [trace_adjoint_mul_re,div_le_iff₀ (by positivity)]
  simpa only [Finset.sum_const,card_univ,nsmul_eq_mul,mul_comm ((Fintype.card ι):ℝ)] using Finset.sum_le_sum (fun x (_ : x ∈ univ) => hc x)

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- A size-independent fourth moment at any fixed real time. -/
theorem finiteTransferLaw_fourth_le (hH : qᴴ=q) (t : ℝ) (n : ℕ) :
    ∫ j, j^4 ∂finiteTransferLaw hH n t ≤ ((4*‖q‖^2+8*‖q‖^2*|t|)*|t|)^2 := by
  rw [finiteTransferLaw,chargeLaw_fourth]
  apply (trace_square_opNorm _).trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [abs_neg] using spin_second_commutator_norm q n (-t)

theorem integrable_finiteTransferLaw (hH : qᴴ=q) (t : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (finiteTransferLaw hH n t) := integrable_chargeLaw .. 

end Kpz.Experiment

