import Kpz.YangianCorrected.CellJoin

/-!
# Norm cost of a connected string

The real parameter estimate uses unitary joins and hence has no
length loss. For the analytic estimate we keep the two operator
norms of each inner row and the inverse norm of each join.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

variable {G A : Type*} [Group G] [NormedRing A]

def action (f : G →* A) : G →* AddMonoid.End A where
  toFun g := {
    toFun x := f g * x * f g⁻¹
    map_zero' := by simp
    map_add' := by intros;rw [mul_add,add_mul] }
  map_one' := by
    ext x
    change f 1 * x * f (1⁻¹:G) = x
    simp
  map_mul' g h := by
    ext x
    change f (g*h) * x * f (g*h)⁻¹ = f g * (f h * x * f h⁻¹) * f g⁻¹
    simp [mul_assoc]

theorem action_one (f : G →* A) (g : G) : action f g 1 = 1 := by
  change f g * 1 * f g⁻¹ = 1
  rw [mul_one,← map_mul,mul_inv_cancel,map_one]

theorem action_bound (f : G →* A) (g : G) (x : A) :
    ‖action f g x‖ ≤ ‖f g‖ * ‖f g⁻¹‖ * ‖x‖ := by
  change ‖f g * x * f g⁻¹‖ ≤ _
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans_eq (by ring))

theorem difference_bound (f : G →* A) (g : G) (x : A) :
    ‖action f g x - x‖ ≤ (2*‖f g - 1‖*‖f g⁻¹‖) * ‖x‖ := by
  have he : action f g x - x = ((f g-1)*x - x*(f g-1))*f g⁻¹ := by
    change f g * x * f g⁻¹ - x = _
    rw [sub_mul (f g),mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right,sub_mul,
      mul_assoc x,← map_mul,mul_inv_cancel,map_one,mul_one]
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_nonneg _)).trans_eq (by ring)

theorem factor (f : G →* A) (z : G × G) (x : A) :
    ‖(action f z.1 - 1) (action f z.2 x)‖ ≤
      (2*‖f z.1 - 1‖*‖f z.1⁻¹‖) * (‖f z.2‖ * ‖f z.2⁻¹‖) * ‖x‖ := by
  rw [mul_assoc]
  exact (difference_bound f z.1 _).trans
    (mul_le_mul_of_nonneg_left (action_bound f z.2 x) (by positivity))

theorem linked_step (ρ : G →* AddMonoid.End A) (z : G × G) (w : List (G × G)) (x : A) :
    linked ρ (z::w) x = (ρ z.1 - 1) (ρ z.2 (linked ρ w x)) := rfl

theorem linked_bound {I : Type*} (ρ : G →* AddMonoid.End A) (z : I → G × G)
    (cost : I → ℝ) (w : List I) (h : ∀ i ∈ w, 0 ≤ cost i)
    (hc : ∀ i ∈ w, ∀ x, ‖(ρ (z i).1-1) (ρ (z i).2 x)‖ ≤ cost i * ‖x‖) (x : A) :
    ‖linked ρ (w.map z) x‖ ≤ (w.map cost).prod * ‖x‖ := by
  induction w with
  | nil => simp only [List.map_nil,List.prod_nil,one_mul];exact le_refl _
  | cons i w ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,mul_assoc,linked_step]
    refine (hc i (by simp) _).trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => h j (by simp [hj])) (fun j hj => hc j (by simp [hj]))) (h i (by simp)))

end Kpz.Yangian.Corrected.CellWord
