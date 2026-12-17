import Kpz.Profile.ScatterQuadraticCenter
import Kpz.Profile.ScatterSectorSum

/-!
# Casimir eigenvalues without a nondegeneracy hypothesis
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {μ ν : Fin d → ℂ} {x y : ι → ℂ}

namespace Sectors

def halfSum (d : ℕ) (i : Fin d) : ℝ := ((d : ℝ) - 1)/2 - i.val

def value (w : Fin d → ℝ) : ℝ := w ⬝ᵥ w + 2 * (halfSum d ⬝ᵥ w)

lemma term_sum (μ : Fin d → ℂ) :
    ∑ i, ∑ j, term μ i j =
      ∑ i : Fin d, (μ i * μ i + 2 * (halfSum d i : ℂ) * μ i) := by
  have he (i j : Fin d) : term μ i j =
      (if i = j then μ i * μ i else 0) +
        ((if j < i then μ j else 0) - (if j < i then μ i else 0)) := by
    unfold term
    split_ifs <;> simp
  have hh (i : Fin d) : (∑ j : Fin d, if i < j then μ i else 0) =
      ((d : ℂ) - 1 - i.val) * μ i := by
    rw [← sum_filter,show (univ.filter fun j => i < j) = Ioi i by ext; simp,
      sum_const,nsmul_eq_mul,Fin.card_Ioi,Nat.cast_sub (show i.val ≤ d-1 by omega),
      Nat.cast_sub (show 1 ≤ d by have := i.isLt; omega),
      Nat.cast_one]
  have hl (i : Fin d) : (∑ j : Fin d, if j < i then μ i else 0) =
      (i.val : ℂ) * μ i := by
    rw [← sum_filter,show (univ.filter fun j => j < i) = Iio i by ext; simp,
      sum_const,nsmul_eq_mul,Fin.card_Iio]
  simp only [he,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f:=fun i j : Fin d => if j < i then μ j else 0),
    ← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hh,hl]
  simp [halfSum]
  ring

lemma value_on (hb : Brackets X X) (hx : Extremal X x μ)
    (hr : ∀ i, μ i = ((μ i).re : ℂ)) :
    quadratic X *ᵥ x = (value (fun i => (μ i).re) : ℂ) • x := by
  rw [quad_highest hb hx,term_sum]
  congr 1
  simp only [value,dotProduct,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_ofNat,mul_sum,← hr,← sum_add_distrib,mul_assoc]

lemma value_sector (hb : Brackets X X) (hh : Xᴴ = X) (j : Label X) :
    quadratic X * P X j.val = (value (fun i => (j.val i).re) : ℂ) • P X j.val := by
  apply sub_eq_zero.mp
  apply test hb hh
  · intro i k
    exact ((quad_comm hb i k).mul_left (comm hb hh j.val i k)).sub_left
      ((comm hb hh j.val i k).smul_left _)
  intro x _ μ hx
  rw [sub_mulVec,← mulVec_mulVec,smul_mulVec,sub_eq_zero]
  by_cases he : μ = j.val
  · subst μ
    rw [fixes hx,value_on hb hx (label_real hh j)]
  rw [kills hh hx he,mulVec_zero,smul_zero]

end Sectors
end Kpz.Profile.Scatter
