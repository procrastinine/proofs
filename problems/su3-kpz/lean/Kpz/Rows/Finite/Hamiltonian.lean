import Kpz.CurrentBound.LocalCurrent

/-! # Finite nearest-neighbor Hamiltonian and its local continuity equation -/

noncomputable section

open Matrix Finset Kpz.Lax

namespace Kpz.Rows.Finite

open Kpz.CurrentBound

variable {d : ℕ} [NeZero d] {r : ℕ}

variable (d) in
/-- `H_I = Σ_{x=0}^{r-2} P_{x,x+1}` on `(ℂ^d)^{⊗r}`. -/
def HI (r : ℕ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ∑ x : Fin r, if h : x.val + 1 < r then Psw x ⟨x.val + 1, h⟩ else 0

lemma fin_ne_succ {x : Fin r} (h : x.val + 1 < r) : x ≠ ⟨x.val + 1, h⟩ := by
  intro e; have := congrArg Fin.val e; simp at this

lemma HI_conjTranspose : (HI d r)ᴴ = HI d r := by
  unfold HI
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact Psw_conjTranspose (fin_ne_succ h)
  · exact conjTranspose_zero

/-- The normalized pairing `⟨A, B⟩ = d^{-r} Tr(A^* B)` on `(ℂ^d)^{⊗r}`. -/
def pairK (A B : Matrix (Cfg d r) (Cfg d r) ℂ) : ℂ := ((d : ℂ) ^ r)⁻¹ * trace (Aᴴ * B)

lemma pairK_swap (A B : Matrix (Cfg d r) (Cfg d r) ℂ) : pairK B A = star (pairK A B) := by
  unfold pairK
  rw [star_mul', ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  simp

/-- The finite continuity equation `i[H_I, q_x] = j_{x-1} - j_x` at an interior site `x`
(`Kpz.Lax`'s `jcur` convention `j_y = i(q_y - q_{y+1})P_{y,y+1}`). -/
theorem continuity (q : Matrix (Fin d) (Fin d) ℂ) (x : Fin r) (h1 : 1 ≤ x.val)
    (h2 : x.val + 1 < r) :
    Complex.I • (HI d r * loc x q - loc x q * HI d r)
      = jcur q ⟨x.val - 1, by omega⟩ x - jcur q x ⟨x.val + 1, h2⟩ := by
  set xm : Fin r := ⟨x.val - 1, by omega⟩ with hxm
  have hne : xm ≠ x := by
    intro e; have := congrArg Fin.val e; simp only [hxm] at this; omega
  have hxm1 : xm.val + 1 < r := by simp only [hxm]; omega
  have hxmx : (⟨xm.val + 1, hxm1⟩ : Fin r) = x := Fin.ext (by simp only [hxm]; omega)
  unfold HI
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
    Fintype.sum_eq_add xm x hne]
  · rw [dif_pos hxm1, dif_pos h2, hxmx]
    unfold jcur
    rw [← loc_mul_Psw hne q, ← loc'_mul_Psw (fin_ne_succ h2) q, Matrix.sub_mul, Matrix.sub_mul]
    module
  · intro y hy
    split_ifs with hy1
    · have c := swap_comm_of (comm_loc_of_ne (Ne.symm hy.2) q)
        (comm_loc_of_ne (j := ⟨y.val + 1, hy1⟩) (by
          intro e; apply hy.1; ext; have := congrArg Fin.val e; simp only [hxm] at this ⊢
          omega) q)
      rw [Psw, c.eq, sub_self, smul_zero]
    · rw [Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero]

/-- lem:charge-current(i) in finite volume: `[H_I, q_x] = i(j_x - j_{x-1})` at interior `x`. -/
theorem charge_current_i (q : Matrix (Fin d) (Fin d) ℂ) (x : Fin r) (h1 : 1 ≤ x.val)
    (h2 : x.val + 1 < r) :
    HI d r * loc x q - loc x q * HI d r
      = Complex.I • (jcur q x ⟨x.val + 1, h2⟩ - jcur q ⟨x.val - 1, by omega⟩ x) := by
  have h := congrArg (fun M => (-Complex.I) • M) (continuity q x h1 h2)
  simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h
  rw [h]
  module

/-- The continuity equation in the normalized `xcur` convention (`S^y x = j_y/√χ`). -/
theorem continuity_x (q : Matrix (Fin d) (Fin d) ℂ) (x : Fin r) (h1 : 1 ≤ x.val)
    (h2 : x.val + 1 < r) :
    ((Real.sqrt (chi q) : ℝ) : ℂ)⁻¹ • (Complex.I • (HI d r * loc x q - loc x q * HI d r))
      = xcur q ⟨x.val - 1, by omega⟩ x - xcur q x ⟨x.val + 1, h2⟩ := by
  rw [continuity q x h1 h2, smul_sub]
  rfl

end Kpz.Rows.Finite
