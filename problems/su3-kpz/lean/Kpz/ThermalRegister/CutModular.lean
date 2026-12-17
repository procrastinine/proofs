import Kpz.ThermalRegister.CutLocalRatios

/-!
# Modular estimate for the tail of a central insertion

Right multiplication in a thermal norm requires an imaginary-time
bound on the error. We sum the successive local differences after
this evolution. Choosing a sufficiently large rate before the
evolution leaves any prescribed rate afterwards.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] [Nonempty α] (η : Bond d) (t u : ℝ)
  {X Y : Joint α d (edges n+1)} {B q : ℝ}

def modularRate (u : ℝ) := Real.exp (4 * |u| * ‖η.h‖)

def modularPrice (B q : ℝ) :=
  2 * (centrePrice η t B (q * modularRate η u) * (modularRate η u * localityFactor η u))

lemma modularPrice_pos (B q : ℝ) : 0 < modularPrice η t u B q :=
  mul_pos (by norm_num) (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (localityFactor_pos _ _)))

lemma Middle.ratio_imag_step (S₀ : Finset (Fin (edges n))) (hx : Middle n 1 X) (hy : Middle n 1 Y)
    (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) (hq : 0 < q)
    (k : ℕ) (hk : 1+(k+1) ≤ edges n) :
    ‖imaginary (siteHom α _ (bondEnergy η S₀)) u (Auxiliary.ratio η (centreSite n) X Y t (1+(k+1)) -
      Auxiliary.ratio η (centreSite n) X Y t (1+k))‖ ≤
      modularPrice η t u B q * (1/q)^(k+1) := by
  have hr : 0 < modularRate η u := Real.exp_pos _
  have he := hx.ratio_step η t hy hX hY (mul_pos hq hr) k
  have hl (j : ℕ) := (hx.weaken (show 1 ≤ 1+j by omega)).ratio η t
    (hy.weaken (show 1 ≤ 1+j by omega))
  have hm := (hl (k+1)).sub ((hl k).weaken (show 1+k ≤ 1+(k+1) by omega))
  refine (hm.imaginary_norm η _ u hk).trans ?_
  have hh := localityFactor_pos η u
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  change 2 * ((centrePrice η t B _ * _) *
    (modularRate η u ^ (1+(k+1)) * localityFactor η u)) ≤ _
  rw [modularPrice,pow_add (modularRate η u) 1 (k+1),pow_one,
      show 1/(q*modularRate η u) = 1/q / modularRate η u from (div_div _ _ _).symm,
      div_pow (1/q) (modularRate η u)]
  have hp := (pow_pos hr (k+1)).ne'
  refine le_of_eq ?_
  generalize (1/q)^(k+1) = z
  field_simp

lemma Middle.ratio_imag_tail_on (S₀ : Finset (Fin (edges n))) (hx : Middle n 1 X) (hy : Middle n 1 Y)
    (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ edges n) :
    ‖imaginary (siteHom α _ (bondEnergy η S₀)) u (Auxiliary.ratio η (centreSite n) X Y t (edges n) -
      Auxiliary.ratio η (centreSite n) X Y t r)‖ ≤
      modularPrice η t u B q * q * (1/q)^r := by
  let f (k : ℕ) := imaginary (siteHom α _ (bondEnergy η S₀)) u
    (Auxiliary.ratio η (centreSite n) X Y t (1+k))
  let c := modularPrice η t u B q
  have hc : 0 < c := modularPrice_pos _ _ _ _ _
  have hp : 0 < q := by linarith
  have ht : 1/q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hq
  have ht' : 1/q < 1 := by linarith
  have he (i j : ℕ) :
      imaginary (siteHom α _ (bondEnergy η S₀)) u (Auxiliary.ratio η (centreSite n) X Y t (1+i) -
        Auxiliary.ratio η (centreSite n) X Y t (1+j)) = f i - f j := by
    simp only [f,imaginary,Matrix.mul_sub,Matrix.sub_mul]
  have hs : ‖f (edges n-1) - f (r-1)‖ ≤ c * (1/q)^(r-1) := by
    have hv : f (edges n-1) - f (r-1) =
        ∑ i ∈ Finset.Ico (r-1) (edges n-1), (f (i+1)-f i) := by
      rw [Finset.sum_Ico_eq_sub _ (by omega),Finset.sum_range_sub,Finset.sum_range_sub,
        sub_sub_sub_cancel_right]
    rw [hv]
    calc
      _ ≤ ∑ i ∈ Finset.Ico (r-1) (edges n-1), c * (1/q)^(i+1) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        rw [← he]
        exact hx.ratio_imag_step η t u S₀ hy hX hY hp i (by have := (Finset.mem_Ico.mp hi).2; omega)
      _ = (c * (1/q)) * ∑ i ∈ Finset.Ico (r-1) (edges n-1), (1/q:ℝ)^i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      _ ≤ (c * (1/q)) * ((1/q:ℝ)^(r-1) / (1-1/q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) ht') (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr ht'),mul_right_comm c]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← he,show 1+(edges n-1) = edges n by omega,show 1+(r-1) = r by omega] at hs
  refine hs.trans (le_of_eq ?_)
  rw [show r = (r-1)+1 from by omega] -- expand the final power
  simp only [Nat.add_sub_cancel,pow_succ,c]
  field_simp

lemma Middle.ratio_imag_tail (hx : Middle n 1 X) (hy : Middle n 1 Y)
    (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ edges n) :
    ‖imaginary (splitFree η α n) u (Auxiliary.ratio η (centreSite n) X Y t (edges n) -
      Auxiliary.ratio η (centreSite n) X Y t r)‖ ≤
      modularPrice η t u B q * q * (1/q)^r := by
  rw [splitFree_erase]
  exact hx.ratio_imag_tail_on η t u _ hy hX hY hq hr hrn

end Auxiliary
end Kpz.ThermalTransport
