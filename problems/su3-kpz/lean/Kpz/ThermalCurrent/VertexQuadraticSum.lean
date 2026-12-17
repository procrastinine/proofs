import Kpz.ThermalCurrent.VertexQuadratic

/-!
# Finite sums of consecutive representations

The inclusions of the summands vanish beyond the cutoff. This
convention gives a common formula for raising an index, including
the last summand where the result is zero.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

structure Slices (α : Type) [Fintype α] [DecidableEq α]
    (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (s : ℕ) where
  put : ∀ j, Matrix α (ι j) ℂ
  iso : ∀ j, j ≤ s → (put j)ᴴ * put j = 1
  orth : ∀ i j, i ≠ j → (put i)ᴴ * put j = 0
  stop : ∀ j, s < j → put j = 0
  complete : ∑ j ∈ range (s+1), put j * (put j)ᴴ = 1

namespace Slices

variable (ι) (s)
abbrev Space := Σ j : Fin (s+1), ι j.val

def injection (j : ℕ) : Matrix (Space s ι) (ι j) ℂ :=
  if hj : j ≤ s then (1 : Mat (Space s ι)).submatrix id
    (fun i => ⟨⟨j,Nat.lt_succ_of_le hj⟩,i⟩)
  else 0

omit [∀ j, Fintype (ι j)] in
lemma inject_apply {j : ℕ} (hj : j ≤ s) (x : Space s ι) (i : ι j) :
    injection s ι j x i =
      if x = ⟨⟨j,Nat.lt_succ_of_le hj⟩,i⟩ then 1 else 0 := by
  rw [injection,dite_eq_left hj,submatrix_apply,Matrix.one_apply,id_eq]

lemma injection_mul {i j : ℕ} (hi : i ≤ s) (hj : j ≤ s) (x : ι i) (y : ι j) :
    ((injection s ι i)ᴴ * injection s ι j) x y =
      if (⟨⟨i,Nat.lt_succ_of_le hi⟩,x⟩ : Space s ι) = ⟨⟨j,Nat.lt_succ_of_le hj⟩,y⟩
        then 1 else 0 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,inject_apply s ι hi,
    inject_apply s ι hj,apply_ite star,star_one,star_zero,ite_mul,zero_mul,one_mul,
    sum_ite_eq',mem_univ,ite_true]

def standard : Slices (Space s ι) ι s where
  put := injection s ι
  iso := by
    intro j hj
    ext x y
    rw [injection_mul s ι hj hj,Matrix.one_apply]
    simp
  orth := by
    intro i j hij
    by_cases hi : i ≤ s
    · by_cases hj : j ≤ s
      · ext x y
        rw [injection_mul s ι hi hj]
        refine ite_eq_right ?_
        exact fun h => hij (congrArg (fun z : Space s ι => z.1.val) h)
      rw [show injection s ι j = 0 by rw [injection,dite_eq_right hj],Matrix.mul_zero]
    rw [show injection s ι i = 0 by rw [injection,dite_eq_right hi],Matrix.conjTranspose_zero,
      Matrix.zero_mul]
  stop := fun j hj => by rw [injection,dite_eq_right (not_le.mpr hj)]
  complete := by
    ext x y
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    have he : ∀ j : Fin (s+1), ∀ z : ι j,
        injection s ι j x z * star (injection s ι j y z) =
        (if (⟨j,z⟩ : Space s ι) = x then if x = y then (1:ℂ) else 0 else 0) := by
      intro j z
      rw [inject_apply s ι (Nat.le_of_lt_succ j.isLt),inject_apply s ι (Nat.le_of_lt_succ j.isLt)]
      by_cases hx : x = ⟨j,z⟩
      · subst x
        by_cases hy : y = ⟨j,z⟩
        · subst y; simp
        simp [hy,Ne.symm hy]
      simp [hx,Ne.symm hx]
    simp_rw [he]
    rw [← Fintype.sum_sigma (fun z : Space s ι => if z = x then if x = y then (1:ℂ) else 0 else 0)]
    simp [Matrix.one_apply]

variable {ι s} (Q : Slices α ι s)

theorem ext_right {X Y : Mat α}
    (he : ∀ j, j ≤ s → X * Q.put j = Y * Q.put j) : X = Y := by
  conv_lhs => rw [← Matrix.mul_one X,← Q.complete,Matrix.mul_sum]
  conv_rhs => rw [← Matrix.mul_one Y,← Q.complete,Matrix.mul_sum]
  exact sum_congr rfl fun j hj => by rw [← Matrix.mul_assoc,he j (Nat.le_of_lt_succ (mem_range.mp hj)),
    Matrix.mul_assoc]

theorem ext_left {β : Type} {X Y : Matrix α β ℂ}
    (he : ∀ j, j ≤ s → (Q.put j)ᴴ * X = (Q.put j)ᴴ * Y) : X = Y := by
  conv_lhs => rw [← Matrix.one_mul X,← Q.complete,Matrix.sum_mul]
  conv_rhs => rw [← Matrix.one_mul Y,← Q.complete,Matrix.sum_mul]
  exact sum_congr rfl fun j hj => by rw [Matrix.mul_assoc,he j (Nat.le_of_lt_succ (mem_range.mp hj)),
    Matrix.mul_assoc]

def diag (D : ∀ j, Mat (ι j)) : Mat α :=
  ∑ j ∈ range (s+1), Q.put j * D j * (Q.put j)ᴴ

def up (E : ∀ j, Matrix (ι (j+1)) (ι j) ℂ) : Mat α :=
  ∑ j ∈ range (s+1), Q.put (j+1) * E j * (Q.put j)ᴴ

lemma diag_put (D : ∀ j, Mat (ι j)) (j : ℕ) :
    Q.diag D * Q.put j = Q.put j * D j := by
  by_cases hj : j ≤ s
  · rw [diag,Matrix.sum_mul,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · rw [Matrix.mul_assoc,Q.iso j hj,Matrix.mul_one]
    intro i _ hij
    rw [Matrix.mul_assoc,Q.orth i j hij,Matrix.mul_zero]
  rw [Q.stop j (lt_of_not_ge hj),Matrix.mul_zero,Matrix.zero_mul]

lemma up_put (E : ∀ j, Matrix (ι (j+1)) (ι j) ℂ) (j : ℕ) :
    Q.up E * Q.put j = Q.put (j+1) * E j := by
  by_cases hj : j ≤ s
  · rw [up,Matrix.sum_mul,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · rw [Matrix.mul_assoc,Q.iso j hj,Matrix.mul_one]
    intro i _ hij
    rw [Matrix.mul_assoc,Q.orth i j hij,Matrix.mul_zero]
  rw [Q.stop j (by omega),Q.stop (j+1) (by omega),Matrix.mul_zero,Matrix.zero_mul]

lemma down_put (E : ∀ j, Matrix (ι (j+1)) (ι j) ℂ) (j : ℕ) (hj : j+1 ≤ s) :
    (Q.up E)ᴴ * Q.put (j+1) = Q.put j * (E j)ᴴ := by
  rw [up,conjTranspose_sum,Matrix.sum_mul,sum_eq_single_of_mem j (mem_range.mpr (show j < s+1 by omega))]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,Q.iso _ hj,Matrix.mul_one]
  intro i _ hij
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,Q.orth (i+1) (j+1) (by omega),Matrix.mul_zero,
    Matrix.mul_zero]

lemma down_zero (E : ∀ j, Matrix (ι (j+1)) (ι j) ℂ) :
    (Q.up E)ᴴ * Q.put 0 = 0 := by
  rw [up,conjTranspose_sum,Matrix.sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,Q.orth (i+1) 0 (by omega),Matrix.mul_zero,
    Matrix.mul_zero]

end Slices
end Quadratic
end Kpz.ThermalCurrent
