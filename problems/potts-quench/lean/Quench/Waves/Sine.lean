module

public import Quench.Waves.Determinant
public import Quench.Waves.Turns

/-!
# The common phase of the centred Fourier determinant
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology Real
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
variable {γ c x y : ℝ} {u : Fin n → ℝ}

namespace Fermion

/-- A common, nonzero scalar depending only on particle number. -/
def scale (n : ℕ) : ℂ := ∏ i : Fin n, ∏ _ ∈ Ioi i, 2 * Complex.I

theorem scale_ne (n : ℕ) : scale n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  exact fun _ _ => mul_ne_zero two_ne_zero Complex.I_ne_zero

def sineProduct (f : Fin n → ℝ) := ∏ i, ∏ j ∈ Ioi i, sin (2 * π * (f j-f i))

theorem sineProduct_pos {f : Fin n → ℝ} (hm : StrictMono f)
    (hb : ∀ i, f i ∈ Set.Ico 0 (1/2)) : 0 < sineProduct f := by
  apply prod_pos
  intro i _
  apply prod_pos
  intro j hj
  have hl := hm (mem_Ioi.mp hj)
  exact sin_pos_of_pos_of_lt_pi (by have := sub_pos.mpr hl; positivity)
    (by nlinarith [pi_pos,(hb j).2,(hb i).1])

private theorem difference (x y : ℝ) :
    circle (2*y) - circle (2*x) =
       (circle x * circle y) * (2 * Complex.I * ↑(sin (2*π*(y-x)))) := by
  have hs : circle (y-x) - circle (x-y) = 2 * Complex.I * ↑(sin (2*π*(y-x))) := by
    rw [circle,circle,← neg_sub y x,Complex.ofReal_neg,mul_neg,neg_mul,Complex.exp_mul_I,
      Complex.exp_neg]
    rw [← Complex.exp_neg,← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    push_cast
    ring
  rw [← hs,mul_sub,← circle_add,← circle_add,← circle_add]
  ring_nf

private theorem phases (z : Fin n → ℂ) :
    (∏ i, ∏ j ∈ Ioi i, z i * z j) = ∏ i, z i ^ (n-1) := by
  have he : (∏ i, ∏ j ∈ Ioi i, z j) = ∏ j, ∏ _ ∈ Iio j, z j :=
    Finset.prod_comm' (by simp)
  simp only [prod_mul_distrib,he]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h : Disjoint (Ioi i) (Iio i) := by
    rw [Finset.disjoint_left]
    exact fun j hj h => (mem_Ioi.mp hj).not_gt (mem_Iio.mp h)
  have hs : Ioi i ∪ Iio i = univ.erase i := by
    ext j
    simp only [mem_union,mem_Ioi,mem_Iio,mem_erase,mem_univ,and_true]
    omega
  rw [← prod_union h,hs]
  simp

theorem alternant (f : Fin n → ℝ) :
    (Matrix.of fun i (j : Fin n) =>
      (circle (f i) ^ (n-1))⁻¹ * circle (2*f i) ^ j.val).det =
      scale n * ↑(sineProduct f) := by
  let z i := circle (f i)
  let v i := circle (2*f i)
  change (Matrix.of fun i j => (z i ^ (n-1))⁻¹ * (vandermonde v) i j).det = _
  rw [det_mul_column,det_vandermonde,prod_inv_distrib]
  have h : ∀ i j, v j - v i =
      (z i * z j) * (2 * Complex.I * ↑(sin (2*π*(f j-f i)))) :=
    fun i j => difference (f i) (f j)
  have hp := phases z
  simp only [prod_mul_distrib] at hp
  simp only [h,prod_mul_distrib,scale,sineProduct,Complex.ofReal_prod]
  rw [hp]
  have hz : (∏ i, z i ^ (n-1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (circle_ne _)
  rw [inv_mul_cancel_left₀ hz]

end Fermion

end Quench.Bethe
end
