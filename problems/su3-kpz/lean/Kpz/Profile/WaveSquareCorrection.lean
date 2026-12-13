module

public import Kpz.Profile.WaveSquareExpectation
public import Kpz.Profile.WaveSquarePrices

/-!
# The finite-colour correction

Unitarity relates the commutators with the shift and its inverse.
Consequently only one Hilbert--Schmidt commutator bound is needed
to control both of the double commutators in the circle equation.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

/-- The squared fluctuation estimate on a square of side at most L. -/
def forcing (L n : ℝ) : ℝ := (10^36 * L^6 * (log L)^2 / n)^2

variable {L n : ℝ}

private lemma correction_price (hL : 10^27 ≤ L) (hn : L^9 ≤ n) :
    (1/(2*n^2))*(4*(2*10^18*L^3)) ≤ forcing L n := by
  have hl : 1 ≤ L := le_trans (by norm_num) hL
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hn' : 0 < n := (pow_pos hl' _).trans_le hn
  have hg : 1 ≤ log L := by
    have hh := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith only [hh,log_ten_lower]
  unfold forcing
  field_simp
  have ha : 1 ≤ L^9 * (log L)^4 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hl) (one_le_pow₀ hg)
  linarith only [ha]

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

def correction (K Z : A) (n : ℝ) : A :=
  (1/(2*n^2):ℝ) • (bracket (bracket K Z) Z + bracket (bracket K (star Z)) (star Z))

theorem HilbertIdeal.correction_bound (I : HilbertIdeal E A) (K Z : A) (hu : Z ∈ unitary A)
    (hz : ‖Z‖ ≤ 1) (hz' : ‖star Z‖ ≤ 1)
    (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (hc : ∃ J, I.op J = bracket K Z ∧ ‖J‖ ≤ 2*10^18*L^3) :
    ∃ R, I.op R = correction K Z n ∧ ‖R‖ ≤ forcing L n := by
  obtain ⟨J,hJ,hb⟩ := hc
  let J' := -I.sandwich (star Z) (star Z) J
  have hJ' : I.op J' = bracket K (star Z) := by
    unfold J'
    rw [map_neg,I.op_sandwich,hJ,bracket,mul_sub,sub_mul,
      ← mul_assoc (star Z) K Z, mul_assoc (star Z * K) Z,
      ← mul_assoc (star Z) Z K, Unitary.star_mul_self_of_mem hu,
      Unitary.mul_star_self_of_mem hu,one_mul,mul_one,neg_sub,bracket]
  refine ⟨(1/(2*n^2):ℝ) • (-I.ad Z J - I.ad (star Z) J'),?_,?_⟩
  · rw [map_smul,map_sub,map_neg,I.op_ad,I.op_ad,hJ,hJ',correction]
    congr 1
    unfold bracket
    abel
  · rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ 1/(2*n^2) by positivity)]
    refine le_trans ?_ (correction_price hL hn)
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    rw [norm_neg]
    have hv : ‖J'‖ ≤ ‖J‖ := (norm_neg _).trans_le (I.sandwich_norm _ _ J hz' hz')
    linarith only [I.ad_norm Z J hz,I.ad_norm (star Z) J' hz',hb,hv]

end Kpz.Profile.UniformColour.Certificate.Square
