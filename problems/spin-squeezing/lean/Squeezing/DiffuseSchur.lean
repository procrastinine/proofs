module

public import Squeezing.DiffuseGrowth

@[expose] public section

/-!
# A rectangular Schur estimate for root sums of squares
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C : ℝ}

def len (w : ι → ℝ) := ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖

theorem len_pos (w : ι → ℝ) : 0 ≤ len w := norm_nonneg _

theorem len_sq (w : ι → ℝ) : len w ^ 2 = ∑ i, w i ^ 2 := by
  simp only [len,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem len_abs (w : ι → ℝ) : len (fun i => |w i|) = len w := by
  apply (sq_eq_sq₀ (len_pos _) (len_pos _)).mp
  simp only [len_sq,sq_abs]

theorem len_mono {f g : ι → ℝ} (h : ∀ i, |f i| ≤ g i) : len f ≤ len g := by
  rw [←sq_le_sq₀ (len_pos _) (len_pos _),len_sq,len_sq]
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((h i).trans (le_abs_self _))

theorem len_add (f g : ι → ℝ) : len (fun i => f i + g i) ≤ len f + len g :=
  norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g : EuclideanSpace ℝ ι)

theorem len_upper {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    len f ≤ len g :=
  len_mono fun i => (abs_of_nonneg (hf i)).le.trans (h i)

theorem len_scale (f : ι → ℝ) (c : ℝ) : len (fun i => c*f i) = |c| * len f := by
  change ‖c • (WithLp.toLp 2 f : EuclideanSpace ℝ ι)‖ = _
  rw [norm_smul,Real.norm_eq_abs]
  rfl

structure Schur (M : ι → κ → ℝ) (C : ℝ) : Prop where
  positive : 0 ≤ C
  nonneg : ∀ i j, 0 ≤ M i j
  row : ∀ i, ∑ j, M i j ≤ C
  column : ∀ j, ∑ i, M i j ≤ C

namespace Schur
variable {M : ι → κ → ℝ}

theorem flip (h : Schur M C) : Schur (fun j i => M i j) C :=
  ⟨h.positive,fun i j => h.nonneg j i,h.column,h.row⟩

theorem grow (h : Schur M C) {D : ℝ} (hd : C ≤ D) : Schur M D :=
  ⟨h.positive.trans hd,h.nonneg,fun i => (h.row i).trans hd,fun j => (h.column j).trans hd⟩

theorem weight (h : Schur M C) (w : κ → ℝ) (i : ι) :
    (∑ j, M i j*w j)^2 ≤ C * ∑ j, M i j*(w j)^2 := by
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (M i j))
    (fun j => Real.sqrt (M i j)*w j)
  simp only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (h.nonneg i _)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (h.row i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (h.nonneg i j) (sq_nonneg _)))

theorem estimate (h : Schur M C) (w : κ → ℝ) :
    len (fun i => ∑ j, M i j*w j) ≤ C * len w := by
  have hc := h.positive
  rw [←sq_le_sq₀ (len_pos _) (mul_nonneg hc (len_pos _)),len_sq,mul_pow,len_sq,sq C,
    mul_assoc]
  refine (Finset.sum_le_sum fun i _ => h.weight w i).trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.column j) (sq_nonneg _)

theorem control (h : Schur M C) {f : ι → ℝ} {w : κ → ℝ}
    (hb : ∀ i, |f i| ≤ ∑ j, M i j*w j) : len f ≤ C * len w :=
  (len_mono hb).trans (h.estimate w)

end Schur

end Squeezing.DiffuseSpin
