module

public import Squeezing.WaveQuantumCorner

@[expose] public section

/-!
# Variation of two-site rows and columns
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

variable {r : ℕ}

def exclude (X : Block E) := X-right (lift (vacuum (corner X)))

theorem GridVariation.first_columns (h : GridVariation l c d X) (hr : r ≤ l)
    (v : ℕ → ℕ → E) :
    box l ((X - right (corner X)) (trimBox r v)) ≤ 4*r*c*box r v := by
  have hh := h.compressed.columns hr (pack l (trimBox r v))
  rw [pack_trimBox,center_through _ _ hr,pack_mass] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) h.first)
  apply (mass_mono hr _).trans
  rw [pack_mass,trimBox_mass _ hr]

theorem GridVariation.second_columns (h : GridVariation l c d X) (hr : r ≤ l)
    (v : ℕ → ℕ → E) :
    box l (right (center (corner X)) (trimBox r v)) ≤ 4*r*d*box r v := by
  have hd := h.second
  rw [←sq_le_sq₀ (box_nonneg _ _) (mul_nonneg (by positivity) (box_nonneg _ _)),box_rows,
    mul_pow,box_rows,mul_sum]
  have he : ∀ i, r ≤ i → right (center (corner X)) (trimBox r v) i = 0 := by
    intro i hi
    rw [right_apply,trimBox,ite_eq_right (not_lt.mpr hi),map_zero]
  rw [←sum_subset (f:=fun i => mass l (right (center (corner X)) (trimBox r v) i)^2)
    (range_mono hr) (fun i _ hi => by
      simp [he i (le_of_not_gt (by simpa using hi)),mass_zero])]
  apply sum_le_sum
  intro i hi
  rw [right_apply,trimBox,ite_eq_left (mem_range.mp hi),←mul_pow]
  exact pow_le_pow_left₀ (mass_nonneg _ _) (h.corner_bound.columns hr (v i)) _

theorem GridVariation.columns (h : GridVariation l c d X) (hr : r ≤ l) (v : ℕ → ℕ → E) :
    box l (exclude X (trimBox r v)) ≤ 4*r*(c+d)*box r v := by
  have he : exclude X = X - right (corner X) + right (center (corner X)) := by
    rw [exclude,center,right_sub]
    abel
  rw [he,LinearMap.add_apply]
  exact (box_add _ _ _).trans ((add_le_add (h.first_columns hr v)
    (h.second_columns hr v)).trans (le_of_eq (by ring)))

def point (a b : ℕ) (y : E) (i : ℕ) := if i = a then source b y else 0

omit [NormedSpace ℂ E] in
theorem point_self (a b : ℕ) (y : E) : point a b y a b = y := by simp [point,source]

omit [NormedSpace ℂ E] in
theorem trimBox_expand (r : ℕ) (v : ℕ → ℕ → E) :
    trimBox r v = ∑ i ∈ range r, ∑ j ∈ range r, point i j (v i j) := by
  funext i j
  simp only [trimBox,Finset.sum_apply,point,ite_apply,source,Pi.zero_apply]
  rw [sum_comm]
  simp [trim]

section
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P Q : Block H}

def GridAdjoint (l : ℕ) (P Q : Block H) : Prop :=
  ∀ i < l, ∀ j < l, ∀ a < l, ∀ b < l, ∀ x y : H,
    ⟪x,P (point a b y) i j⟫_ℂ = ⟪Q (point i j x) a b,y⟫_ℂ

theorem GridAdjoint.central (h : GridAdjoint l P Q) :
    GridAdjoint l (exclude P) (exclude Q) := by
  intro i hi j hj a ha b hb x y
  change ⟪x,P (point a b y) i j - vacuum (corner P) (point a b y i j)⟫_ℂ =
    ⟪Q (point i j x) a b-vacuum (corner Q) (point i j x a b),y⟫_ℂ
  rw [inner_sub_right,inner_sub_left,h i hi j hj a ha b hb]
  by_cases hh : i=a
  · subst a
    by_cases he : j=b
    · subst b
      rw [point_self,point_self]
      exact congrArg (_ - ·) (h 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) x y)
    simp [point,source,he,Ne.symm he]
  simp [point,hh,Ne.symm hh]

theorem square_inner (u v : ℕ → ℕ → H) (l : ℕ) :
    ⟪square l u,square l v⟫_ℂ = ∑ i ∈ range l, ∑ j ∈ range l, ⟪u i j,v i j⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [←Fin.sum_univ_eq_sum_range]
  rfl

theorem GridAdjoint.rectangle (h : GridAdjoint l P Q) (hr : r ≤ l)
    (u v : ℕ → ℕ → H) :
    ⟪square r u,square r (P (trimBox l v))⟫_ℂ =
      ⟪square l (Q (trimBox r u)),square l v⟫_ℂ := by
  rw [square_inner,square_inner,trimBox_expand,trimBox_expand]
  simp only [map_sum,Finset.sum_apply,inner_sum,sum_inner]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact h i ((mem_range.mp hi).trans_le hr) j ((mem_range.mp hj).trans_le hr)
    a (mem_range.mp ha) b (mem_range.mp hb) (u i j) (v a b)

theorem GridAdjoint.rows (h : GridAdjoint l P Q) (hq : GridVariation l c d Q)
    (hr : r ≤ l) (v : ℕ → ℕ → H) :
    box r (exclude P (trimBox l v)) ≤ 4*r*(c+d)*box l v := by
  let u := exclude P (trimBox l v)
  change box r u ≤ _
  rcases (box_nonneg r u).eq_or_lt with h0|h0
  · rw [←h0]
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg hq.first hq.second)) (box_nonneg _ _)
  apply (mul_le_mul_iff_left₀ h0).mp
  have he : ‖⟪square r u,square r u⟫_ℂ‖ = box r u ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
    rfl
  rw [←sq,←he]
  change ‖⟪square r u,square r (exclude P (trimBox l v))⟫_ℂ‖ ≤ _
  rw [h.central.rectangle hr]
  apply (norm_inner_le_norm _ _).trans
  exact (mul_le_mul_of_nonneg_right (hq.columns hr u) (box_nonneg l v)).trans
    (le_of_eq (by ring))

end
end Squeezing.WaveQuantum
