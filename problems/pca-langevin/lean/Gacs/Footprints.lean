import Gacs.LocalWeights

/-!
# A criterion in terms of the disturbances touching each cell

Write `F i` for the finite set of cells affected by disturbance `i`.
The sum of `b i * factor ^ (F i).card` through each cell must be small.
The weights of different configurations can vary arbitrarily,
subject to the factorization and size bounds. Changing only weights
that involve one specified cell changes the total by a bounded factor.
-/

open Finset Real

noncomputable section

namespace Gacs.LocalWeights

variable {ι X : Type*}

structure Footprints (ι X : Type*) [DecidableEq X] where
  F : ι → Finset X
  b : ι → ℝ
  δ : ℝ
  factor : ℝ
  nonempty : ∀ i, (F i).Nonempty
  nonneg : ∀ i, 0 ≤ b i
  small : δ ≤ 1 / 2
  growth : exp (4 * δ) ≤ factor
  budget : ∀ x : X, ∀ L : Finset ι,
    (∑ i ∈ L, if x ∈ F i then b i * factor ^ (F i).card else 0) ≤ δ

namespace Footprints

variable [DecidableEq X] (P : Footprints ι X)

def r (i : ι) := P.b i * P.factor ^ (P.F i).card

def atCell (x : X) (i : ι) := if x ∈ P.F i then P.r i else 0

def toll (x : X) (i : ι) := exp (4 * P.atCell x i)

theorem r_nonneg (i : ι) : 0 ≤ P.r i :=
  mul_nonneg (P.nonneg i) (pow_nonneg ((exp_pos _).le.trans P.growth) _)

theorem at_nonneg (x : X) (i : ι) : 0 ≤ P.atCell x i := by
  unfold atCell
  split <;> simp [P.r_nonneg i]

theorem r_le (i : ι) : P.r i ≤ 1 / 2 := by
  obtain ⟨x,h⟩ := P.nonempty i
  have hb := P.budget x {i}
  simpa [h,r] using hb.trans P.small

theorem toll_ge (x : X) (i : ι) : 1 ≤ P.toll x i :=
  one_le_exp_iff.mpr (mul_nonneg (by norm_num) (P.at_nonneg x i))

theorem toll_le (x : X) (L : Finset ι) :
    (∏ i ∈ L, P.toll x i) ≤ exp (4 * P.δ) := by
  simp only [toll, ← exp_sum, ← mul_sum]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (P.budget x L) (by norm_num))

theorem two_suffices {δ : ℝ} (h : δ ≤ 1/8) : exp (4 * δ) ≤ 2 := by
  calc
    _ ≤ exp (1/2) := exp_le_exp.mpr (by linarith [h])
    _ ≤ 1 / (1 - 1/2) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 2 := by norm_num

theorem pay_cell {x : X} {i : ι} (hx : x ∈ P.F i) :
    1 + P.r i ≤ P.toll x i * (1 - P.r i) := by
  simp only [toll, atCell, ite_eq_left hx]
  have hr := P.r_le i
  calc
    _ ≤ (4 * P.r i + 1) * (1 - P.r i) := by
      nlinarith [mul_nonneg (P.r_nonneg i) (show 0 ≤ 1 - 2 * P.r i by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith)

/-- Each pair is charged at all common cells. -/
def control : Control ι where
  touch i j := ∃ x ∈ P.F i, x ∈ P.F j
  b := P.b
  r := P.r
  c i j := ∏ x ∈ P.F i, P.toll x j
  b_nonneg := P.nonneg
  c_one i j := one_le_prod₀ fun x _ => P.toll_ge x j
  small i := by linarith [P.r_le i]
  budget i L := by
    rw [prod_comm, r]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg i)
    calc
      _ ≤ ∏ _x ∈ P.F i, P.factor :=
        prod_le_prod₀ (fun x _ => le_trans zero_le_one
          (one_le_prod₀ fun j _ => P.toll_ge x j))
          (fun x _ => (P.toll_le x L).trans P.growth)
      _ = _ := by simp
  pay i j h := by
    obtain ⟨x,hi,hj⟩ := h
    have hh : P.toll x j ≤ ∏ y ∈ P.F i, P.toll y j := by
      rw [← insert_erase hi, prod_insert (notMem_erase x (P.F i))]
      exact le_mul_of_one_le_right (le_trans zero_le_one (P.toll_ge x j))
        (one_le_prod₀ fun y _ => P.toll_ge y j)
    exact le_trans (P.pay_cell hj) (mul_le_mul_of_nonneg_right hh (by linarith [P.r_le j]))

variable [DecidableEq ι] {P} {w v : Finset ι → ℝ}

theorem compare_product (hw : P.control.Admissible w) (hv : P.control.Admissible v)
    {x : X} (he : ∀ A, (∀ i ∈ A, x ∉ P.F i) → w A = v A) (L : Finset ι) :
    Z w L ≤ (∏ j ∈ L, P.toll x j) * Z v L := by
  induction L using strongInductionOn with
  | _ L ih =>
    by_cases ht : ∃ j ∈ L, x ∈ P.F j
    · obtain ⟨j,hj,hx⟩ := ht
      have h := ih (L.erase j) (erase_ssubset hj)
      have hu := (Control.deletion hw (notMem_erase j L)).2
      have hl := (Control.deletion hv (notMem_erase j L)).1
      rw [insert_erase hj] at hu hl
      have heq : ∏ a ∈ L, P.toll x a =
          P.toll x j * ∏ a ∈ L.erase j, P.toll x a := (mul_prod_erase _ _ hj).symm
      rw [heq]
      have hr := P.r_nonneg j
      have hp : 0 ≤ ∏ a ∈ L.erase j, P.toll x a :=
        le_trans zero_le_one (one_le_prod₀ fun a _ => P.toll_ge x a)
      have hz := (Control.positive hv (L.erase j)).le
      calc
        _ ≤ (1 + P.r j) * Z w (L.erase j) := hu
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 + P.r j)
        _ ≤ (P.toll x j * (1 - P.r j)) *
            ((∏ a ∈ L.erase j, P.toll x a) * Z v (L.erase j)) :=
          mul_le_mul_of_nonneg_right (P.pay_cell hx) (mul_nonneg hp hz)
        _ = (P.toll x j * ∏ a ∈ L.erase j, P.toll x a) *
            ((1 - P.r j) * Z v (L.erase j)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl
          (mul_nonneg (le_trans zero_le_one (P.toll_ge x j)) hp)
    · have hh : Z w L = Z v L := by
        rw [Z_eq, Z_eq]
        exact sum_congr rfl fun A hA =>
          he A fun i hi hx => ht ⟨i,mem_powerset.mp hA hi,hx⟩
      rw [hh]
      exact le_mul_of_one_le_left (Control.positive hv L).le
        (one_le_prod₀ fun j _ => P.toll_ge x j)

theorem compare (hw : P.control.Admissible w) (hv : P.control.Admissible v)
    {x : X} (he : ∀ A, (∀ i ∈ A, x ∉ P.F i) → w A = v A) (L : Finset ι) :
    Z w L ≤ exp (4 * P.δ) * Z v L :=
  (compare_product hw hv he L).trans
    (mul_le_mul_of_nonneg_right (P.toll_le x L) (Control.positive hv L).le)

end Footprints
end Gacs.LocalWeights
