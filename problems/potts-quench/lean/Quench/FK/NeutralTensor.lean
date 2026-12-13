module

public import Quench.FK.Projection
public import Quench.FK.Invariant
public import Quench.FK.Magnetization

/-!
# Neutral products with a centred factor at every mark

A common permutation of the colours preserves the spin expectation.
Taking this average before the Fourier decomposition allows us to
split a signed product into two neutral positive observables. Projecting
back onto the centred factors is essential when each site is replaced
by an independent average over a column.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {I C V E : Type*} [Fintype I] [Fintype C] [DecidableEq C]

def symTensor (f : I → C → ℝ) (x : I → C) :=
  (∑ g : Equiv.Perm C, ∏ i, f i (g (x i))) / Fintype.card (Equiv.Perm C)

theorem symTensor_invariant (f : I → C → ℝ) : Invariant (symTensor f) := by
  intro g x
  exact congrArg (· / (Fintype.card (Equiv.Perm C) : ℝ)) (Equiv.sum_comp
    (Equiv.mulRight g) (fun h : Equiv.Perm C => ∏ i, f i (h (x i))))

theorem symTensor_fixed {f : I → C → ℝ} (hf : ∀ i, ∑ c, f i c = 0) :
    projectTensor (symTensor f) = symTensor f := by
  funext x
  simp only [projectTensor,symTensor,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [sum_comm]
  refine congrArg (· / (Fintype.card (Equiv.Perm C):ℝ)) (sum_congr rfl fun g _ => ?_)
  exact project_fixed (f := fun i c => f i (g c)) (fun i => (Equiv.sum_comp g (f i)).trans
    (hf i)) x

namespace Model

variable [Fintype V] [DecidableEq V] (P : Model V E) (r : Setoid V) (T : Finset E)

theorem spin_mean_perm (g : Equiv.Perm C) (F : (V → C) → ℝ) :
    P.spinMean r T (fun x => F (g ∘ x)) = P.spinMean r T F := by
  unfold spinMean spinTotal colourSum
  refine congrArg (· / _) (Fintype.sum_equiv ((Equiv.refl V).arrowCongr g) _ _ fun x => ?_)
  change _ = if r ≤ Setoid.ker (g ∘ x) then P.spinWeight T (g ∘ x) * F (g ∘ x) else 0
  rw [invariant_ker,P.invariant_weight]

theorem spin_mean_symTensor (v : I → V) (f : I → C → ℝ) :
    P.spinMean r T (fun x => symTensor f (x ∘ v)) =
      P.spinMean r T (fun x => ∏ i, f i (x (v i))) := by
  let F (x : V → C) := ∏ i, f i (x (v i))
  change P.spinMean r T (fun x => (∑ g : Equiv.Perm C, F (g ∘ x)) / _) = P.spinMean r T F
  simp only [div_eq_inv_mul,spin_mean_mul,spin_mean_sum,P.spin_mean_perm,sum_const,
    card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

end Model

variable [AddCommGroup C] {F : (I → C) → ℝ}

def NeutralTensor (F : (I → C) → ℝ) : Prop :=
  ∀ c : C, ∀ x : I → C, F (fun i => x i + c) = F x

theorem NeutralTensor.project (h : NeutralTensor F) : NeutralTensor (projectTensor F) := by
  intro c x
  refine Fintype.sum_equiv (Equiv.subRight (fun _ : I => c)) _ _ fun y => ?_
  have he : F (fun i => y i - c) = F y := by simpa [sub_eq_add_neg] using h (-c) y
  change _ = F (fun i => y i - c) * ∏ i, contrast (x i) (y i - c)
  rw [he]
  simp [contrast,δ,eq_sub_iff_add_eq]

omit [DecidableEq C] in
def subtractAt (j : I) : (I → C) →+ (I → C) where
  toFun x i := x i - x j
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp; abel

omit [Fintype I] [Fintype C] [DecidableEq C] in
theorem subtractAt_neutral (j : I) (F : (I → C) → ℝ) :
    NeutralTensor (fun x => F (subtractAt j x)) := by
  intro c x
  exact congrArg F (by ext;simp [subtractAt])

theorem split_tensor [Nonempty I] (hq : 1 < q C)
    {f : I → C → ℝ} (hf : ∀ i, ∑ c, f i c = 0) :
    ∃ G H : (I → C) → ℝ,
      PositiveFourier (projectTensor G) ∧ PositiveFourier (projectTensor H) ∧
      NeutralTensor (projectTensor G) ∧ NeutralTensor (projectTensor H) ∧
      symTensor f = fun x => projectTensor G x - projectTensor H x := by
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨G,H,hG,hH,he⟩ := positive_span (symTensor f)
    (fun x => symTensor_invariant f (Equiv.neg C) x)
  refine ⟨_,_,project_positive hq (hG.pull (subtractAt j)),project_positive hq
    (hH.pull (subtractAt j)),(subtractAt_neutral j G).project,
    (subtractAt_neutral j H).project,?_⟩
  rw [← symTensor_fixed hf]
  funext x
  simp only [projectTensor,← sum_sub_distrib,← sub_mul]
  refine sum_congr rfl fun y _ => congrArg (· * _) ?_
  exact (symTensor_invariant f (Equiv.subRight (y j)) y).symm.trans
    (congrFun he (subtractAt j y))

end Quench.FK
