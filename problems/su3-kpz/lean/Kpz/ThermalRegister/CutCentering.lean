import Kpz.ThermalRegister.CutProjection

/-!
# A direct bound for removing both finite half components

When two components have been made orthogonal for the split Gibbs
state, each one's norm in the cut state is at most the square of the
comparison constant times the norm of their sum. This suffices for
centering and requires no iteration of the two half projections.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

variable [Nonempty α] (β : ℝ) {r : ℕ} {A : Joint α d (edges n+1)}

def TestBound (b : Bool) (A : Joint α d (edges n+1)) (D : ℝ) : Prop :=
  ∀ X : Joint α d (edges n+1), Half b (n+2) X →
    ‖gibbs (T.centre n) β (Xᴴ * A)‖ ≤ D * T.rms β n X

lemma local_component {D : Bool → ℝ} (hd : ∀ b, 0 ≤ D b)
    (h : ∀ b, T.TestBound β b A (D b))
    {Y : Joint α d (edges n+1)} (hy : Y ∈ localSides α d n r) :
    ‖gibbs (T.centre n) β (Yᴴ * A)‖ ≤
      (D false + D true) * splitCost η β T.B ^ 2 * T.rms β n Y := by
  obtain ⟨U,hu,V,hv,he,h₁,h₂⟩ := sides_decompose η β hy
  have hc := splitCost_pos η β T.B
  have h₃ := (T.split_to_rms β n U).trans (mul_le_mul_of_nonneg_left
    (h₁.trans (T.rms_to_split β n Y)) hc.le)
  have h₄ := (T.split_to_rms β n V).trans (mul_le_mul_of_nonneg_left
    (h₂.trans (T.rms_to_split β n Y)) hc.le)
  conv_lhs => rw [he,conjTranspose_add,Matrix.add_mul,gibbs_add]
  refine (norm_add_le _ _).trans ((add_le_add
    ((h false U hu.1).trans (mul_le_mul_of_nonneg_left h₃ (hd false)))
    ((h true V hv.1).trans (mul_le_mul_of_nonneg_left h₄ (hd true)))).trans ?_)
  exact le_of_eq (by ring)

lemma centre_project_all (ha : Middle n r A) :
    ∃ X : Joint α d (edges n+1), Middle n r X ∧ T.rms β n X ≤ T.rms β n A ∧
      (∀ D : Bool → ℝ, (∀ b, 0 ≤ D b) → (∀ b, T.TestBound β b A (D b)) →
        T.rms β n (A-X) ≤ (D false+D true) * splitCost η β T.B ^ 2) ∧
      ∀ B ∈ localSides α d n r, gibbs (T.centre n) β (Bᴴ * X) = 0 := by
  obtain ⟨Y,hY,_,hX,ho⟩ := thermal_project (localSides α d n r) (T.centre_herm n) β A
  refine ⟨A-Y,ha.sub (localSides_middle hY),hX,?_,ho⟩
  intro D hd h
  rw [sub_sub_cancel]
  have hc := T.local_component β hd h hY
  have he := ho Y hY
  rw [Matrix.mul_sub,gibbs_sub,sub_eq_zero] at he
  rw [he] at hc
  have hu : T.rms β n Y ^ 2 ≤ _ :=
    (T.rms_sq β n Y).le.trans ((Complex.re_le_norm _).trans hc)
  by_cases hp : T.rms β n Y = 0
  · rw [hp]
    exact mul_nonneg (add_nonneg (hd _) (hd _)) (sq_nonneg _)
  rw [pow_two] at hu
  exact le_of_mul_le_mul_right hu (lt_of_le_of_ne (T.rms_nonneg β n Y) (Ne.symm hp))

lemma centre_project {D : Bool → ℝ} (hd : ∀ b, 0 ≤ D b)
    (h : ∀ b, T.TestBound β b A (D b)) (ha : Middle n r A) :
    ∃ X : Joint α d (edges n+1), Middle n r X ∧ T.rms β n X ≤ T.rms β n A ∧
      T.rms β n (A-X) ≤ (D false+D true) * splitCost η β T.B ^ 2 ∧
      ∀ B ∈ localSides α d n r, gibbs (T.centre n) β (Bᴴ * X) = 0 := by
  obtain ⟨X,hX,hn,he,ho⟩ := T.centre_project_all β ha
  exact ⟨X,hX,hn,he D hd h,ho⟩

end Train
end Kpz.ThermalTransport
