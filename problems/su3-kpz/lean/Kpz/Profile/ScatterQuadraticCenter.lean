import Kpz.Profile.ScatterSectorOperators

/-!
# The quadratic central element of the matrix-unit action

In the transposed convention a highest vector is killed by the
generators with row index larger than column index. The two possible
orders of each pair then give a single diagonal difference.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {μ ν : Fin d → ℂ} {x y : ι → ℂ}

namespace Sectors

def quadratic (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) := ∑ i, ∑ j, X i j * X j i

lemma quad_comm (hb : Brackets X X) (k l : Fin d) :
    Commute (quadratic X) (X k l) := by
  have step (i j : Fin d) : X k l * (X i j * X j i) - X i j * X j i * X k l =
      ((if k = j then X i l else 0) - if i = l then X k j else 0) * X j i +
      X i j * ((if k = i then X j l else 0) - if j = l then X k i else 0) := by
    rw [← hb k l i j, ← hb k l j i,sub_mul,mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  symm
  change X k l * quadratic X = quadratic X * X k l
  apply sub_eq_zero.mp
  simp only [quadratic,mul_sum,sum_mul,← sum_sub_distrib,step]
  simp [sub_mul,mul_sub,ite_mul,mul_ite,sum_add_distrib,sum_sub_distrib]

def term (μ : Fin d → ℂ) (i j : Fin d) :=
  (if i = j then μ i * μ i else 0) + (if j < i then μ j - μ i else 0)

lemma quad_term (hb : Brackets X X) (hx : Extremal X x μ) (i j : Fin d) :
    (X i j * X j i) *ᵥ x = term μ i j • x := by
  rcases lt_trichotomy i j with hl|hl|hl
  · simp [← mulVec_mulVec,hx.kill j i hl,term,hl.ne,not_lt.mpr hl.le]
  · subst j
    rw [← mulVec_mulVec,hx.diag,mulVec_smul,hx.diag,smul_smul]
    simp [term]
  · have he := hb i j j i
    rw [ite_eq_left rfl,ite_eq_left rfl] at he
    rw [sub_eq_iff_eq_add.mp he,add_mulVec,← mulVec_mulVec,hx.kill i j hl,mulVec_zero,
      add_zero,sub_mulVec,hx.diag,hx.diag,← sub_smul]
    simp [term,hl,hl.ne']

lemma quad_highest (hb : Brackets X X) (hx : Extremal X x μ) :
    quadratic X *ᵥ x = (∑ i, ∑ j, term μ i j) • x := by
  simp only [quadratic,sum_mulVec,quad_term hb hx,sum_smul]

end Sectors
end Kpz.Profile.Scatter
