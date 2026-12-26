import Kpz.YangianCorrected.PairUnitary
import Kpz.YangianCorrected.RotorSpin

/-!
# Exchange of two rows with a doublet

At a doublet site the rows of two spins are linear in the rapidity.
On every pair of total-spin sectors the exchange relation is an
equation between two numbers. Its solution is a product of phases,
and the resulting unitary depends only on the difference of the two
rapidities.
-/

noncomputable section
open Matrix Finset Complex Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Doublet Fundamental Fundamental.Braid

section Phases
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {d : ℝ} {t : ℕ} {q p : Triple A} {P : Fin (t+1) → A}

/-- The ratio of the exchange on two neighbouring total-spin sectors. -/
def linkStep (d δ : ℝ) (j : ℕ) : ℂ := ((δ:ℂ)+I*totalSpin d (j+1))/((δ:ℂ)-I*totalSpin d (j+1))

def linkPhase (d δ : ℝ) (i : ℕ) : ℂ := ∏ j ∈ range i, linkStep d δ j

/-- The exchange at rapidity difference `δ`. -/
def linkMatrix (P : Fin (t+1) → A) (d δ : ℝ) : A :=
  ∑ i : Fin (t+1), linkPhase d δ i • P i

lemma spin_pos (hd : 0 ≤ d) (j : ℕ) : 0 < totalSpin d (j+1) := by
  unfold totalSpin
  positivity

lemma link_den (hd : 0 ≤ d) (δ : ℝ) (j : ℕ) : (δ:ℂ)-I*totalSpin d (j+1) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact (spin_pos hd j).ne' this

lemma link_num (hd : 0 ≤ d) (δ : ℝ) (j : ℕ) : (δ:ℂ)+I*totalSpin d (j+1) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact (spin_pos hd j).ne' this

lemma linkStep_unit (hd : 0 ≤ d) (δ : ℝ) (j : ℕ) : star (linkStep d δ j)*linkStep d δ j = 1 := by
  have h₁ := link_den hd δ j
  have h₂ := link_num hd δ j
  have e : star (linkStep d δ j) = ((δ:ℂ)-I*totalSpin d (j+1))/((δ:ℂ)+I*totalSpin d (j+1)) := by
    simp [linkStep,sub_eq_add_neg]
  rw [e,linkStep]
  field_simp

lemma linkPhase_unit (hd : 0 ≤ d) (δ : ℝ) (i : ℕ) : star (linkPhase d δ i)*linkPhase d δ i = 1 := by
  induction i with
  | zero => simp [linkPhase]
  | succ i ih =>
    rw [linkPhase,prod_range_succ,star_mul',mul_mul_mul_comm,linkStep_unit hd,mul_one]
    exact ih

/-- At the rapidities used in the approximate interchange the two families of phases agree. -/
lemma linkPhase_eq {z : ℝ} (hz : z ≠ 0) (i : ℕ) : linkPhase d (z⁻¹*d) i = Doublet.phase d (z:ℂ) i := by
  unfold linkPhase Doublet.phase
  refine prod_congr rfl fun j _ => ?_
  have h : (z:ℂ) ≠ 0 := by exact_mod_cast hz
  unfold linkStep Doublet.step Doublet.shift
  push_cast
  rw [← mul_div_mul_left ((z:ℂ)⁻¹*d+I*totalSpin d (j+1)) _ h]
  congr 1 <;> field_simp

lemma linkMatrix_eq {z : ℝ} (hz : z ≠ 0) : linkMatrix P d (z⁻¹*d) = intertwiner P d (z:ℂ) := by
  unfold linkMatrix intertwiner
  exact sum_congr rfl fun i _ => by rw [linkPhase_eq hz]

omit [NormedAlgebra ℂ A] in
lemma Fundamental.Braid.Resolution.ext_blocks (h : Resolution P) {U V : A} (he : ∀ i j, P i*U*P j = P i*V*P j) : U = V := by
  have f (Z : A) : ∑ i, ∑ j, P i*Z*P j = Z := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,h.complete,mul_one,one_mul]
  rw [← f U,← f V]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he _ _

lemma Fundamental.Braid.Resolution.link_right (h : Resolution P) (δ : ℝ) (j : Fin (t+1)) :
    linkMatrix P d δ*P j = linkPhase d δ j • P j := by
  rw [linkMatrix,Finset.sum_mul,sum_eq_single j]
  · rw [smul_mul_assoc,h.orth,ite_eq_left rfl]
  · intro i _ hi
    rw [smul_mul_assoc,h.orth,ite_eq_right hi,smul_zero]
  · exact fun hj => (hj (mem_univ _)).elim

lemma Fundamental.Braid.Resolution.link_left (h : Resolution P) (δ : ℝ) (i : Fin (t+1)) :
    P i*linkMatrix P d δ = linkPhase d δ i • P i := by
  rw [linkMatrix,Finset.mul_sum,sum_eq_single i]
  · rw [mul_smul_comm,h.orth,ite_eq_left rfl]
  · intro j _ hj
    rw [mul_smul_comm,h.orth,ite_eq_right hj.symm,smul_zero]
  · exact fun hj => (hj (mem_univ _)).elim

lemma link_ratio (hd : 0 ≤ d) (δ : ℝ) (i : ℕ) :
    linkPhase d δ (i+1)*(2*I*δ+((totalCas d (i+1):ℂ)-(totalCas d i:ℂ))) =
      linkPhase d δ i*(2*I*δ-((totalCas d (i+1):ℂ)-(totalCas d i:ℂ))) := by
  have h := link_den hd δ i
  have hc : (totalCas d (i+1):ℂ)-(totalCas d i:ℂ) = 2*totalSpin d (i+1) := by
    unfold totalCas totalSpin
    push_cast
    ring
  rw [hc,linkPhase,prod_range_succ,← linkPhase,mul_assoc]
  congr 1
  rw [linkStep,div_mul_eq_mul_div,div_eq_iff h]
  linear_combination (4*(δ:ℂ)*totalSpin d (i+1))*I_mul_I

namespace Fundamental.Braid.Ladder

theorem link_equation (h : Ladder q p d P) (hd : 0 ≤ d) (δ : ℝ) (a : Axis) :
    ((2*I*δ) • q a+twist q p a)*linkMatrix P d δ = linkMatrix P d δ*((2*I*δ) • q a-twist q p a) := by
  apply h.toResolution.ext_blocks
  intro i j
  have l (X : A) : P i*(X*linkMatrix P d δ)*P j = linkPhase d δ j • (P i*X*P j) := by
    rw [mul_assoc (P i),mul_assoc X,h.toResolution.link_right,mul_smul_comm,mul_smul_comm,← mul_assoc]
  have r (X : A) : P i*(linkMatrix P d δ*X)*P j = linkPhase d δ i • (P i*X*P j) := by
    rw [← mul_assoc (P i),h.toResolution.link_left,smul_mul_assoc,smul_mul_assoc]
  rw [l,r,mul_add,mul_sub,add_mul,sub_mul,h.block,mul_smul_comm,smul_mul_assoc,← add_smul,← sub_smul,
    smul_smul,smul_smul]
  by_cases h₀ : i.val = j.val
  · have e : i = j := Fin.ext h₀
    subst e
    simp
  by_cases h₁ : i.val+1 = j.val
  · rw [← h₁,link_ratio hd]
  by_cases h₂ : j.val+1 = i.val
  · have e := link_ratio hd δ j.val
    rw [← h₂]
    congr 1
    linear_combination -e
  · rw [h.selection i j a h₀ h₁ h₂,smul_zero,smul_zero]

end Fundamental.Braid.Ladder
end Phases

end Kpz.Yangian.Corrected
