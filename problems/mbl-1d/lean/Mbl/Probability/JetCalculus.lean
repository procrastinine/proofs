module

public import Mbl.Probability.Directional
public import Mbl.Probability.JetHellmann

/-!
# Mixed derivatives of genuine eigenpairs

A local normalized eigenpair of class Cᵏ solves the formal equations at
order k. The parameter space can be any real normed space. The test
directions can repeat or be linearly dependent.
-/

@[expose] public section
noncomputable section

open Filter Finset Matrix
open scoped Topology ContDiff

namespace Mbl.Probability

variable {E ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder α]
    {d : α → E} {x : E}

namespace Jet.Table

variable {A : E → Matrix ι ι ℂ} {C : α → Matrix ι ι ℂ}

lemma affine_entry (hl : ∀ a y (t : ℝ), A (y + t • d a) = A y + (t : ℂ) • C a)
    (i j : ι) : Table d x (fun S y => affine (A y) C S i j) := by
  intro a S ha
  filter_upwards with y
  rw [affine_insert _ _ (before_notMem ha)]
  by_cases he : S = ∅
  · subst S
    simp only [affine_empty, ite_true, hl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (C a i j)).const_add (A y i j)
  · simp only [affine, he, ite_false, Matrix.zero_apply]
    exact hasDerivAt_const _ _

variable [Fintype ι] {u v : ι → Finset α → E → ℂ}

lemma inner (hu : ∀ i, Table d x (u i)) (hv : ∀ i, Table d x (v i)) :
    Table d x (fun S y => overlap (fun T i => u i T y) (fun T i => v i T y) S) := by
  have h := Table.sum univ (fun i _ => (hu i).star.mul (hv i))
  simpa only [overlap, pair, dotProduct, Pi.star_apply, sum_comm (s := univ)] using h

lemma action_entry (hl : ∀ a y (t : ℝ), A (y + t • d a) = A y + (t : ℂ) • C a)
    (hv : ∀ i, Table d x (v i)) (i : ι) :
    Table d x (fun S y => action (affine (A y) C) (fun T j => v j T y) S i) := by
  have h := Table.sum univ (fun j _ => (affine_entry hl i j).mul (hv j))
  simpa only [action, pair, Finset.sum_apply, mulVec, dotProduct,
    sum_comm (s := univ)] using h

lemma transition_entry (hv : ∀ i, Table d x (v i)) (B : Matrix ι ι ℂ) :
    Table d x (fun S y => transition (fun T i => v i T y) (fun T i => v i T y) B S) := by
  have hm (i : ι) : Table d x (fun S y => (B *ᵥ (fun j => v j S y)) i) := by
    have h := Table.sum univ
      (fun j _ => (Table.const d x (B i j)).mul (hv j))
    simpa only [ite_mul, zero_mul, pair_left_zero, mulVec, dotProduct] using h
  exact Table.inner hv hm

end Jet.Table

open Jet

variable [Fintype α] [Fintype ι] {A : E → Matrix ι ι ℂ} {C : α → Matrix ι ι ℂ}
    {e : E → ℝ} {v : E → ι → ℂ}

def JetState.of_mixed (hl : ∀ a y (t : ℝ), A (y + t • d a) = A y + (t : ℂ) • C a)
    (he : ContDiffAt ℝ (Fintype.card α) e x)
    (hv : ∀ i, ContDiffAt ℝ (Fintype.card α) (fun y => v y i) x)
    (hu : ∀ᶠ y in 𝓝 x, star (v y) ⬝ᵥ v y = 1)
    (ha : ∀ᶠ y in 𝓝 x, A y *ᵥ v y = (e y : ℂ) • v y) :
    JetState (affine (A x) C) where
  energy S := mixed d e S x
  vec S i := mixed d (fun y => v y i) S x
  unit S := by
    have h := Table.inner (fun i => table_mixed (hv i) d) (fun i => table_mixed (hv i) d)
    refine (h.congr (Table.const d x 1) ?_ S).eq_of_nhds
    simpa only [EventuallyEq, overlap, pair_empty, mixed_empty, ite_true] using hu
  eigen := by
    funext S i
    have h := Table.action_entry hl (fun j => table_mixed (hv j) d) i
    have k := (table_mixed he d).ofReal.mul (table_mixed (hv i) d)
    have hh : (fun y => action (affine (A y) C)
        (fun T j => mixed d (fun t => v t j) T y) ∅ i) =ᶠ[𝓝 x]
        fun y => pair (fun T U => ((mixed d e T y : ℝ) : ℂ) * mixed d (fun t => v t i) U y) ∅ := by
      filter_upwards [ha] with y hy
      simp only [action, pair_empty, mixed_empty, affine_empty, hy, Pi.smul_apply, smul_eq_mul]
    have h' := (h.congr k hh S).eq_of_nhds
    simpa only [scale, pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h'

theorem Jet.mixed_transition (d : α → E) (S : Finset α)
    (hv : ∀ i, ContDiffAt ℝ (Fintype.card α) (fun y => v y i) x) (B : Matrix ι ι ℂ) :
    mixed d (fun y => elem (v y) B (v y)) S x =
      transition (fun T i => mixed d (fun y => v y i) T x)
        (fun T i => mixed d (fun y => v y i) T x) B S := by
  have hc : ContDiffAt ℝ (Fintype.card α) (fun y => elem (v y) B (v y)) x := by
    have hs (i : ι) : ContDiffAt ℝ (Fintype.card α) (fun y => star (v y i)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp x (hv i)
    simp only [elem, dotProduct, mulVec, Pi.star_apply]
    fun_prop
  refine ((table_mixed hc d).congr
    (Table.transition_entry (fun i => table_mixed (hv i) d) B) ?_ S).eq_of_nhds
  simp [transition]

end Mbl.Probability
