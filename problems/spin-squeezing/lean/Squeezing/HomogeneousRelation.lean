module

public import Squeezing.HomogeneousPencil

@[expose] public section

/-!
# Obstructions detected by the imaginary part of a spectral sum
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

namespace Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

def grouped (n : ι → ℤ) (x : ι → ι) (j : ι) := ∑ i, if j = x i then n i else 0

theorem grouped_sum (n : ι → ℤ) (x : ι → ι) :
    ∑ j, grouped n x j = ∑ i, n i := by
  unfold grouped
  rw [Finset.sum_comm]
  simp

theorem grouped_dot (n : ι → ℤ) (x : ι → ι) (f : ι → ℝ) :
    dot (grouped n x) f = dot n (f ∘ x) := by
  unfold grouped dot
  simp only [Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

omit [DecidableEq ι] in
theorem labels {G : Op N} {b d : OrthonormalBasis ι ℂ (Space N)} {f F : ι → ℝ}
    (h : ∀ i, G (b i) = (F i:ℂ) • b i) (h' : ∀ i, G (d i) = (f i:ℂ) • d i) :
    ∃ x : ι → ι, f = F ∘ x := by
  classical
  have hr (i : ι) : ∃ j, f i = F j := by
    have hv : d i ≠ 0 := d.orthonormal.ne_zero _
    obtain ⟨j,hj⟩ : ∃ j, ⟪b j,d i⟫_ℂ ≠ 0 := by
      by_contra! h0
      apply hv
      conv_lhs => rw [←b.sum_repr (d i)]
      simp [OrthonormalBasis.repr_apply_apply,h0]
    have hz : ⟪b j,G (d i)⟫_ℂ = (F j:ℂ)*⟪b j,d i⟫_ℂ := by
      conv_lhs => rw [←b.sum_repr (d i)]
      simp only [map_sum,map_smul,inner_sum,h,inner_smul_right,b.inner_eq_ite,OrthonormalBasis.repr_apply_apply,
        mul_ite]
      simp [mul_comm]
    rw [h',inner_smul_right] at hz
    exact ⟨j,Complex.ofReal_inj.mp (mul_right_cancel₀ hj hz)⟩
  choose x hx using hr
  exact ⟨x,funext hx⟩

def marked (A G : Op N) := A + Complex.I • G

omit [DecidableEq ι] [Fintype ι] in
theorem marked_values {A G : Op N} {b : ι → Space N} {E F : ι → ℝ}
    (h : ∀ i, A (b i) = (E i:ℂ) • b i) (h' : ∀ i, G (b i) = (F i:ℂ) • b i) (i : ι) :
    marked A G (b i) = ((E i:ℂ) + Complex.I*(F i:ℂ)) • b i := by
  simp [marked,h,h',add_smul,mul_smul]

omit [DecidableEq ι] in
theorem marked_sum (n : ι → ℤ) (E F : ι → ℝ) :
    ∑ i, (n i:ℂ)*((E i:ℂ)+Complex.I*(F i:ℂ)) =
      (dot n E:ℂ)+Complex.I*(dot n F:ℂ) := by
  simp only [dot,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {A G : Op N} {b : OrthonormalBasis ι ℂ (Space N)} {E F : ι → ℝ}

theorem signal_zero (c : OrthonormalBasis ι ℂ (Space N)) (n : ι → ℤ)
    (ha : ∀ i, A (b i) = (E i:ℂ) • b i) (hg : ∀ i, G (b i) = (F i:ℂ) • b i)
    (he : dot n E = 0) : probe c n (Complex.I*(dot n F:ℂ)) (marked A G) = 0 := by
  apply probe_vanishes c n _ (d:=b) (marked_values ha hg)
  rw [marked_sum,he,Complex.ofReal_zero,zero_add]

/-- A relation at any repeated selection of levels can be collected into a
relation on the original list, preserving its coefficient sum. -/
theorem signal_nonzero (c : OrthonormalBasis ι ℂ (Space N)) (n : ι → ℤ) (r : ℝ)
    (ha : ∀ i, A (b i) = (E i:ℂ) • b i) (hg : ∀ i, G (b i) = (F i:ℂ) • b i)
    (he : ∀ m : ι → ℤ, (∑ i, m i) = ∑ i, n i → dot m E = 0 → dot m F ≠ r) :
    probe c n (Complex.I*(r:ℂ)) (marked A G) ≠ 0 := by
  apply probe_survives c n _ (d:=b) (marked_values ha hg)
  intro x hx
  rw [show (∑ i, (n i:ℂ)*((E (x i):ℂ)+Complex.I*(F (x i):ℂ))) =
      (dot n (E ∘ x):ℂ)+Complex.I*(dot n (F ∘ x):ℂ) from
        marked_sum n (E ∘ x) (F ∘ x),←grouped_dot,←grouped_dot] at hx
  apply he _ (grouped_sum n x)
  · simpa using congrArg Complex.re hx
  simpa using congrArg Complex.im hx

end Relations

end Squeezing.Homogeneous
