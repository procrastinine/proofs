import Kpz.Profile.ScatterGapSite

/-!
# A partial trace on three distinct sites
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

/-- Commuting the gate past a register matrix leaves a matrix indexed
by the two ends of the site. -/
def commBlock (W : Tensor ι d) (Y : Matrix ι ι ℂ) : Tensor ι d :=
  Matrix.of fun b f => adM (W f b)ᴴ Y

def commTrace (W X : Tensor ι d) : Tensor ι d :=
  Matrix.of fun b f => ∑ c, commBlock W (X c f) b c

def scattered (W : Tensor ι d) (ρ : ℝ) (Y : Matrix ι ι ℂ) : Tensor ι d :=
  traceLeft W ρ * scalar (Fin d) Y + (ρ:ℂ) • (W * commBlock W Y)

def contracted (W X : Tensor ι d) (ρ : ℝ) : Tensor ι d :=
  traceLeft W ρ * X + (ρ:ℂ) • (W * commTrace W X)

lemma scattered_apply (W : Tensor ι d) (ρ : ℝ) (Y : Matrix ι ι ℂ) (a f : Fin d) :
    scattered W ρ Y a f = ∑ b, (ρ:ℂ) • adM (W f b)ᴴ (W a b * Y) := by
  simp only [scattered, Matrix.add_apply, scalar_right]
  simp only [traceLeft, of_apply,
    sum_mul, Matrix.smul_apply, Matrix.mul_apply, commBlock, smul_sum,
    ad_leibniz, smul_add, sum_add_distrib, Matrix.smul_mul]

lemma contracted_apply (W X : Tensor ι d) (ρ : ℝ) (a f : Fin d) :
    contracted W X ρ a f = ∑ c, scattered W ρ (X c f) a c := by
  simp only [contracted, scattered, Matrix.add_apply, scalar_right]
  simp only [Matrix.mul_apply,
    Matrix.smul_apply, commTrace, of_apply, mul_sum, smul_sum, sum_add_distrib]
  rw [sum_comm (f := fun b c => (ρ:ℂ) • (W a b * commBlock W (X c f) b c))]

/-- The coefficient after tracing a commutator against a spin derivative. -/
def tested (W S X : Tensor ι d) (ρ : ℝ) (a i e f : Fin d) :=
  ∑ c, ∑ b, (ρ:ℂ) • adM (W c b)ᴴ (term W S X (a,b) (c,i) (e,f))

lemma Covariant.tested_eq (hx : Covariant S X) (W : Tensor ι d) (ρ : ℝ) (a i e f : Fin d) :
    tested W S X ρ a i e f = scattered W ρ (X e i) a f -
      (if e = i then contracted W X ρ a f else 0) := by
  have ht (c b : Fin d) :
      (ρ:ℂ) • adM (W c b)ᴴ (term W S X (a,b) (c,i) (e,f)) =
        (if c=f then (ρ:ℂ) • adM (W c b)ᴴ (W a b * X e i) else 0) -
        (if e=i then (ρ:ℂ) • adM (W c b)ᴴ (W a b * X c f) else 0) := by
    rw [term, hx.deriv_eq]
    simp only [block]
    split_ifs <;> simp [adM_apply'', Matrix.mul_sub, Matrix.sub_mul, smul_sub] <;> abel
  rw [tested, contracted_apply]
  simp only [ht, sum_sub_distrib, sum_ite_irrel, sum_const_zero, scattered_apply, sum_ite_eq', mem_univ, ite_true]

lemma Covariant.commBlock_energy (hx : Covariant S X) (W : Tensor ι d) :
    (∑ e, ∑ i, mass (commBlock W (X e i))) = energy W X := by
  rw [← hx.adjoint_energy, energy]
  conv_rhs => rw [sum_comm]
  simp only [mass, commBlock, of_apply, Fintype.sum_prod_type, deriv, block,
    conjTranspose_apply, star_eq_conjTranspose]

lemma Covariant.commTrace_energy (hx : Covariant S X) (W : Tensor ι d) :
    mass (commTrace W X) ≤ d * energy W X := by
  unfold mass commTrace
  simp only [of_apply]
  refine (sum_le_sum (fun b _ => sum_le_sum (fun f _ =>
    sum_sq (fun c => commBlock W (X c f) b c)))).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← hx.commBlock_energy W]
  unfold mass
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun c _ => sum_le_sum fun b _ =>
    single_le_sum (f:=fun t => hn (commBlock W (X c f) b t)^2)
      (fun _ _ => sq_nonneg _) (mem_univ c)

end Kpz.Profile.Scatter.Gap
