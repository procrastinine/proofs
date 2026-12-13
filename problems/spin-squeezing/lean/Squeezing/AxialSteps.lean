module

public import Squeezing.AxialBalance
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Transition weights from a finite spin ladder

The squared entries of the raising operator have row sum $r_i$ and column
sum $r_i+2m_i$, with $m_i$ the charge of state $i$. On every nonzero
entry the two matching sums coincide. Dividing by them gives a unit step
with normalized mass. The same identities imply half-integer charges
without requiring a decomposition into irreducible representations.
-/

noncomputable section
namespace Squeezing.Axial

variable {ι : Type*} [Fintype ι]

/-- Here $E$ labels a conserved energy, $m$ is the charge and $r$ the
squared norm of the raised vector. -/
structure Entries (E m r : ι → ℝ) where
  a : ι → ι → ℝ
  nonneg : ∀ i j, 0 ≤ a i j
  row : ∀ i, ∑ j, a i j = r i
  col : ∀ j, ∑ i, a i j = r j + 2*m j
  jump : ∀ i j, a i j ≠ 0 → E j = E i ∧ m j = m i + 1 ∧ r i = r j + 2*m j

namespace Entries

variable {E m r : ι → ℝ} (d : Entries E m r)

include d

theorem row_nonneg (i : ι) : 0 ≤ r i := by
  rw [←d.row i]
  exact Finset.sum_nonneg fun j _ => d.nonneg i j

theorem col_nonneg (j : ι) : 0 ≤ r j + 2*m j := by
  rw [←d.col j]
  exact Finset.sum_nonneg fun i _ => d.nonneg i j

/-- Normalize a row, or equivalently the matching column. -/
def normalize : Steps m where
  p i j := d.a i j / r i
  nonneg i j := div_nonneg (d.nonneg i j) (d.row_nonneg i)
  step i j h := (d.jump i j (fun h0 => h (by rw [h0,zero_div]))).2.1
  row i := by
    rw [←Finset.sum_div,d.row]
    by_cases hz : r i = 0
    · exact Or.inr ⟨by rw [hz,zero_div], by linarith [d.col_nonneg i]⟩
    · exact Or.inl (div_self hz)
  col j := by
    have he (i : ι) : d.a i j / r i = d.a i j / (r j + 2*m j) := by
      by_cases hz : d.a i j = 0
      · rw [hz,zero_div,zero_div]
      · rw [(d.jump i j hz).2.2]
    simp_rw [he, ←Finset.sum_div, d.col]
    by_cases hz : r j + 2*m j = 0
    · exact Or.inr ⟨by rw [hz,zero_div], by linarith [d.row_nonneg j]⟩
    · exact Or.inl (div_self hz)

theorem conserved (i j : ι) (h : d.normalize.p i j ≠ 0) : E j = E i :=
  (d.jump i j (fun he => h (by change d.a i j / r i = 0; rw [he,zero_div]))).1

/-- In each class with fixed $r+m(m+1)$ and fixed charge modulo one,
the largest and smallest charge sum to zero. -/
theorem twice_integral (i : ι) : ∃ z : ℤ, 2*m i = z := by
  classical
  let c (j : ι) := r j + m j * (m j + 1)
  let s := Finset.univ.filter (fun j => c j = c i ∧ ∃ z : ℤ, m j = m i + z)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, 0, by simp⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s m ⟨i,hi⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image s m ⟨i,hi⟩
  obtain ⟨_,ha',u,hu⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,hz',v,hv⟩ := Finset.mem_filter.mp hz
  have hbottom : r a + 2*m a = 0 := by
    rw [←d.col a]
    apply Finset.sum_eq_zero
    intro j _
    by_contra hj
    obtain ⟨_,hm,hr⟩ := d.jump j a hj
    have hj' : j ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,u-1,?_⟩
      · rw [← ha']
        dsimp [c]
        rw [hr,hm]
        ring
      · push_cast
        linarith
    linarith [hmin j hj']
  have htop : r z = 0 := by
    rw [←d.row z]
    apply Finset.sum_eq_zero
    intro j _
    by_contra hj
    obtain ⟨_,hm,hr⟩ := d.jump z j hj
    have hj' : j ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,v+1,?_⟩
      · rw [←hz']
        dsimp [c]
        rw [hr,hm]
        ring
      · push_cast
        linarith
    linarith [hmax j hj']
  have hfact : (m z - m a + 1)*(m a + m z) = 0 := by
    have h := ha'.trans hz'.symm
    dsimp [c] at h
    linarith
  have hs : m a + m z = 0 := (mul_eq_zero.mp hfact).resolve_left (by linarith [hmin z hz])
  refine ⟨-(u+v), ?_⟩
  push_cast
  linarith

theorem charge_gap (i : ι) : m i = 0 ∨ 1/2 ≤ |m i| := by
  obtain ⟨z,hz⟩ := d.twice_integral i
  by_cases h : z = 0
  · left
    rw [h,Int.cast_zero] at hz
    linarith
  right
  have ha : 1 ≤ |z| := Int.one_le_abs h
  have ha' : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast ha
  rw [←hz,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ha'
  linarith

/-- All multiplicities and conserved energies are allowed. -/
theorem gibbs_moment [Nonempty ι] (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) :
    (∑ i, Real.exp (f (E i) - b * m i ^ 2) * m i ^ 2) /
      (∑ i, Real.exp (f (E i) - b * m i ^ 2)) ≤ 1/(2*b) + 1/4 := by
  apply d.normalize.moment_bound b hb d.charge_gap _ (fun _ => Real.exp_pos _)
  intro i j hij
  apply le_of_eq
  apply quadratic_transfer (d.normalize.step i j hij)
  rw [d.conserved i j hij, d.normalize.step i j hij]
  ring

end Entries
end Squeezing.Axial
