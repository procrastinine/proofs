module

public import Quench.Potts.Pressure.Endpoint

/-!
# An entrywise differential inequality for the positive row

A derivative on the vertical leg is paid for by recolouring the output
site. For a derivative on the other leg we use the diagonal interaction
on the output. If the next site has changed its colour, that recolouring
costs only the row weight times the same one-site sum.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Matrix

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
local notation "RM" => Matrix (J → C) (J → C) ℝ
variable (s : Equiv.Perm J) (b a : J → C) (i : J) {r : ℝ}

omit [Fintype C] in
theorem recolour_prod : recolour i b a =
    ∏ j, if j = i then 1 else δ (a j) (b j) := by
  rw [← mul_prod_erase _ (fun j => if j = i then 1 else δ (a j) (b j)) (mem_univ i)]
  simp only [ite_true, one_mul, recolour]
  exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm

def rest (r : ℝ) := ∏ j ∈ univ.erase i, leg (a j) (a (s j)) r r (b j)

theorem T_leg (r : ℝ) :
    T s r b a = leg (a i) (a (s i)) r r (b i) * rest s b a i r :=
  (mul_prod_erase _ (fun j => leg (a j) (a (s j)) r r (b j)) (mem_univ i)).symm

theorem recolour_mul_T (r : ℝ) :
    (recolour i * T s r : RM) b a =
      (1 + q C * r + q C * r * (r + δ (a i) (a (s i)))) * rest s b a i r := by
  let w (j : J) (z : C) :=
    (if j = i then 1 else δ z (b j)) * leg (a j) (a (s j)) r r z
  have h : (recolour i * T s r : RM) b a = ∏ j, ∑ z, w j z := by
    rw [Matrix.mul_apply, Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [recolour_prod, T, row, ← prod_mul_distrib]
    rfl
  rw [h, ← mul_prod_erase _ (fun j => ∑ z, w j z) (mem_univ i)]
  have hi : ∑ z, w i z = 1 + q C * r + q C * r * (r + δ (a i) (a (s i))) := by
    simp only [w, ite_true, one_mul, leg_sum]
  rw [hi]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hj' := (mem_erase.mp hj).1
  simp [w, hj', δ, ite_mul]

theorem rest_nonneg (hr : 0 ≤ r) : 0 ≤ rest s b a i r := by
  unfold rest
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact prod_nonneg fun _ _ => mul_nonneg (add_nonneg (δ_nonneg _ _) hr)
    (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hq hr) (δ_nonneg _ _)))

omit [Fintype C] in
theorem δ_le_one (x y : C) : δ x y ≤ 1 := by unfold δ; split <;> simp

theorem vertical_cost (hr : 0 ≤ r) :
    (1 + q C * r * δ (a (s i)) (b i)) * rest s b a i r ≤
      (recolour i * T s r : RM) b a := by
  rw [recolour_mul_T]
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ (rest_nonneg s b a i hr)
  refine le_add_of_le_of_nonneg (add_le_add_right ?_ _) ?_
  · exact mul_le_of_le_one_right (by positivity) (δ_le_one _ _)
  · exact mul_nonneg (by positivity) (add_nonneg hr (δ_nonneg _ _))

theorem changed_cost (hr : 0 ≤ r) :
    (1-δ (a i) (b i)) * T s r b a ≤ r * (recolour i * T s r : RM) b a := by
  have hh : (1-δ (a i) (b i)) * (δ (a i) (b i)+r) ≤ r := by
    by_cases ha : a i = b i <;> simp [δ,ha,hr]
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  have h := δ_nonneg (a (s i)) (b i)
  conv_lhs => rw [T_leg s b a i, leg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (vertical_cost s b a i hr) hr)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (rest_nonneg _ _ _ _ hr)

def rowSlope (r : ℝ) : Matrix (J → C) (J → C) ℝ :=
  Matrix.of fun y x => ∑ j,
    ((1 + q C * r * δ (x (s j)) (y j)) + (δ (x j) (y j)+r)*(q C * δ (x (s j)) (y j))) *
      rest s y x j r

theorem T_slope (r : ℝ) : HasDerivAt (fun x => T s x b a) (rowSlope s r b a) r := by
  have h := hasDerivAt_id' r
  have hd (j : J) :
      HasDerivAt (fun t => leg (a j) (a (s j)) t t (b j))
        ((1+q C*r*δ (a (s j)) (b j)) + (δ (a j) (b j)+r)*(q C * δ (a (s j)) (b j))) r := by
    simpa [leg] using (h.const_add (δ (a j) (b j))).fun_mul
      (((h.const_mul (q C)).mul_const (δ (a (s j)) (b j))).const_add 1)
  have hd' := HasDerivAt.fun_finsetProd (u := univ) fun j _ => hd j
  convert hd' using 1
  · rfl
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _


omit [Fintype C] in
theorem delta_cross (x y z : C) : δ x z ≤ δ z y + (1-δ x y) := by
  by_cases h : x = y
  · subst y
    rw [δ_self, sub_self, add_zero, δ_symm]
  · rw [show δ x y = 0 from ite_eq_right h, sub_zero]
    exact (δ_le_one _ _).trans (le_add_of_nonneg_left (δ_nonneg _ _))

theorem oblique_cost (hr : 0 < r) :
    (δ (a i) (b i)+r)*(q C * δ (a (s i)) (b i))*rest s b a i r ≤
      q C * δ (b i) (b (s i)) * T s r b a +
      q C * r * (recolour (s i) * T s r : RM) b a := by
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  let d := δ (a (s i)) (b i)
  have hd : 0 ≤ d := δ_nonneg _ _
  calc
    _ ≤ q C * d * T s r b a := by
      rw [T_leg s b a i, leg]
      have ht := mul_le_mul_of_nonneg_left
        (show 1 ≤ 1 + q C*r*d from le_add_of_nonneg_right (by positivity))
        (show 0 ≤ (δ (a i) (b i)+r)*(q C*d)*rest s b a i r from
          mul_nonneg (mul_nonneg (add_nonneg (δ_nonneg _ _) hr.le) (by positivity))
            (rest_nonneg _ _ _ _ hr.le))
      dsimp [d] at ht ⊢
      linarith
    _ ≤ q C * (δ (b i) (b (s i)) + (1-δ (a (s i)) (b (s i)))) * T s r b a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (delta_cross _ _ _) hq)
        (T_pos s hr _ _).le
    _ ≤ _ := by
      linear_combination q C * changed_cost s b a (s i) hr.le

theorem generator_product (r : ℝ) :
    (G s * T s r : RM) b a =
      ∑ j, ((recolour j * T s r : RM) b a + q C * δ (b j) (b (s j)) * T s r b a) := by
  simp only [Matrix.mul_apply, G_apply, sum_mul, add_mul, sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun c j =>
    q C * δ (c j) (c (s j)) * δ b c * T s r c a)]
  simp [δ, ite_mul, mul_ite]

/-- All entries enjoy the same comparison, with arbitrary site permutation. -/
theorem slope_bound (hr : 0 < r) :
    rowSlope s r b a ≤ (1 + q C*r) * (G s * T s r : RM) b a := by
  let X (j : J) := (recolour j * T s r : RM) b a
  let Y (j : J) := q C * δ (b j) (b (s j)) * T s r b a
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  have e : ∑ j, Y j ≥ 0 :=
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg hq (δ_nonneg _ _)) (T_pos s hr _ _).le
  calc
    _ ≤ ∑ j, (X j + (Y j + q C * r * X (s j))) := by
      unfold rowSlope
      rw [of_apply]
      refine sum_le_sum fun j _ => ?_
      rw [add_mul]
      exact add_le_add (vertical_cost s b a j hr.le) (oblique_cost s b a j hr)
    _ = (∑ j, (X j + Y j)) + q C*r * ∑ j, X j := by
      simp only [sum_add_distrib, ← mul_sum, Equiv.sum_comp s X, add_assoc]
    _ ≤ _ := by
      rw [generator_product]
      change _ ≤ (1+q C*r)*∑ j, (X j + Y j)
      rw [add_mul, one_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sum_add_distrib]
      exact le_add_of_nonneg_right e
end Quench.Potts
end
