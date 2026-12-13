module

public import Quench.Matrices.HeatEigen
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Extracting the lowest spectral component of a vector

For a finite real symmetric matrix and a specified nonzero vector, the
first eigenvalue in its spectral support sets a uniform heat bound. At
that energy shift the entire evolved vector converges to its projection
on the leading eigenspace, including in the presence of degeneracies.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix Filter Topology NormedSpace

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Leading (H : Matrix X X ℝ) (v : X → ℝ) where
  level : ℝ
  vector : X → ℝ
  eigen : H *ᵥ vector = level • vector
  positive : 0 < v ⬝ᵥ vector
  upper : ∀ E t : ℝ, 0 ≤ t → v ⬝ᵥ (exp (t • (E • (1 : Matrix X X ℝ) - H)) *ᵥ v) ≤
    (v ⬝ᵥ v) * Real.exp (t * (E - level))
  limit : Tendsto (fun t : ℝ => exp (t • (level • (1 : Matrix X X ℝ) - H)) *ᵥ v)
    atTop (𝓝 vector)

omit [DecidableEq X] in
theorem norm_pos {x : X → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

theorem eigen_exp [Nonempty X] {H : Matrix X X ℝ} {x : X → ℝ} {c : ℝ}
    (h : H *ᵥ x = c • x) (E t : ℝ) :
    exp (t • (E • (1 : Matrix X X ℝ) - H)) *ᵥ x = Real.exp (t * (E - c)) • x := by
  exact exp_eigen (show (E • (1 : Matrix X X ℝ) - H) *ᵥ x = (E - c) • x by
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]) t

theorem vanish {a b : ℝ} (h : a < b) :
    Tendsto (fun t : ℝ => Real.exp (t * (a-b))) atTop (𝓝 0) := by
  have ht := tendsto_id.atTop_mul_const (sub_pos.mpr h)
  simpa [Function.comp_def, ← mul_neg] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

theorem real_decomposition {H : Matrix X X ℝ} (hh : H.IsHermitian) (v : X → ℝ) :
    ∑ i, (v ⬝ᵥ (hh.eigenvectorBasis i).ofLp) • (hh.eigenvectorBasis i).ofLp = v := by
  have h := congrArg (WithLp.ofLp (p := 2))
    (hh.eigenvectorBasis.sum_repr (WithLp.toLp 2 v))
  simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] using h

theorem leading_exists [Nonempty X] {H : Matrix X X ℝ} (hh : H.IsHermitian)
    {v : X → ℝ} (hv : v ≠ 0) : Nonempty (Leading H v) := by
  let u (i : X) := (hh.eigenvectorBasis i).ofLp
  let a (i : X) := v ⬝ᵥ u i
  let w (i : X) := a i • u i
  let e := hh.eigenvalues
  have decomp : ∑ i, w i = v := real_decomposition hh v
  have he (i) : H *ᵥ w i = e i • w i := by
    unfold w
    rw [Matrix.mulVec_smul, smul_comm (e i)]
    exact congrArg (a i • ·) (hh.mulVec_eigenvectorBasis i)
  have hw (i) : v ⬝ᵥ w i = a i * a i := by rw [show w i = _ from rfl, dotProduct_smul]; rfl
  let support := univ.filter fun i => a i ≠ 0
  have hs : support.Nonempty := by
    by_contra h
    apply hv
    rw [← decomp]
    refine sum_eq_zero fun i hi => ?_
    have hz : a i = 0 := by_contra fun ha => h ⟨i, mem_filter.mpr ⟨hi,ha⟩⟩
    rw [show w i = a i • u i from rfl, hz, zero_smul]
  obtain ⟨i,hi,hmin⟩ := exists_min_image support e hs
  let y (j) := if e j = e i then w j else 0
  refine ⟨⟨e i, ∑ j, y j, ?_, ?_, ?_, ?_⟩⟩
  · rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold y
    split
    · rename_i h
      rw [he,h]
    simp
  · rw [dotProduct_sum]
    refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _, ?_⟩
    · unfold y
      split
      · rw [hw]; exact mul_self_nonneg _
      simp
    rw [show y i = w i by simp [y], hw]
    exact mul_self_pos.mpr (mem_filter.mp hi).2
  · intro E t ht
    conv_lhs => rhs; rhs; rw [← decomp]
    conv_rhs => lhs; rhs; rw [← decomp]
    rw [Matrix.mulVec_sum, dotProduct_sum, dotProduct_sum, sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [eigen_exp (he j), dotProduct_smul, smul_eq_mul, hw, mul_comm]
    by_cases h : a j = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hmin j (mem_filter.mpr ⟨hj,h⟩)) E) ht))
      (mul_self_nonneg _)
  · have hl (j) (hj : j ∈ univ) :
        Tendsto (fun t : ℝ => exp (t • (e i • (1 : Matrix X X ℝ) - H)) *ᵥ w j)
          atTop (𝓝 (y j)) := by
      simp only [eigen_exp (he j), y]
      split
      · rename_i h
        simp [h]
      rename_i h
      by_cases hz : a j = 0
      · simp [w,hz]
      have hlt := lt_of_le_of_ne (hmin j (mem_filter.mpr ⟨hj,hz⟩)) (Ne.symm h)
      simpa using (vanish hlt).smul (tendsto_const_nhds (x := w j))
    have h := tendsto_finsetSum _ hl
    simpa only [← Matrix.mulVec_sum, decomp] using h

end Quench.Heat
