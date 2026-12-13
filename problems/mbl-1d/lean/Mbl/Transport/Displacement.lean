module

public import Mbl.Transport.Profile
public import Mbl.Transport.Dynamics

/-!
# The second spatial moment of charge correlations

Conservation of total charge cancels the terms involving only the
initial or only the final position. A unitary evolution converts the
remaining cross term into a squared Hilbert norm. The identity holds
for any real coordinates on a finite set of sites.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace Mbl.Transport

open Mbl.Limits

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : E ≃ₗᵢ[ℂ] E} {q : ι → E}

lemma profile_pair (U : E ≃ₗᵢ[ℂ] E) (q : ι → E) (a b : ι → ℝ) :
    (∑ i, ∑ j, a i * b j * (⟪q i, U (q j) - q j⟫_ℂ).re) =
      (⟪profile q (fun i => (a i : ℂ)), U (profile q (fun j => (b j : ℂ))) -
        profile q (fun j => (b j : ℂ))⟫_ℂ).re := by
  simp only [profile, map_sum, map_smul, ← sum_sub_distrib, ← smul_sub,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_assoc]
  rw [sum_comm]
  simp only [mul_sum, mul_left_comm]

theorem spatial_moment (ht : U (∑ i, q i) = ∑ i, q i) (a : ι → ℝ) :
    ‖U (profile q (fun i => (a i : ℂ))) - profile q (fun i => (a i : ℂ))‖^2 =
      ∑ i, ∑ j, (a i - a j)^2 * (⟪q i, U (q j) - q j⟫_ℂ).re := by
  let x := profile q (fun i => (a i : ℂ))
  let y := profile q (fun i => ((a i ^ 2 : ℝ) : ℂ))
  let g := fun i j => (⟪q i, U (q j) - q j⟫_ℂ).re
  have ho : profile q (fun _ => ((1:ℝ) : ℂ)) = ∑ i, q i := by simp [profile]
  have hl : (∑ i, ∑ j, (a i)^2 * 1 * g i j) = 0 := by
    rw [show (∑ i, ∑ j, (a i)^2 * 1 * g i j) = _ from
      profile_pair U q (fun i => (a i)^2) (fun _ => 1), ho, ht, sub_self, inner_zero_right]
    rfl
  have hr : (∑ i, ∑ j, 1 * (a j)^2 * g i j) = 0 := by
    have hh := U.inner_map_map (∑ i, q i) y
    rw [ht] at hh
    rw [show (∑ i, ∑ j, 1 * (a j)^2 * g i j) = _ from
      profile_pair U q (fun _ => 1) (fun j => (a j)^2), ho]
    change (⟪∑ i, q i, U y - y⟫_ℂ).re = 0
    rw [inner_sub_right, hh, sub_self]
    rfl
  have hc : (∑ i, ∑ j, a i * a j * g i j) = (⟪x,U x - x⟫_ℂ).re :=
    profile_pair U q a a
  have he (i j : ι) : (a i - a j)^2 * g i j =
      (a i)^2 * 1 * g i j + 1 * (a j)^2 * g i j - 2 * (a i * a j * g i j) := by ring
  change ‖U x - x‖^2 = ∑ i, ∑ j, (a i - a j)^2 * g i j
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp_rw [← mul_sum] at hl
  rw [hl, hr, hc, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
    U.norm_map, inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

section Chain

variable {n : ℕ} {Q : Fin (n+1) → E}

def position (n : ℕ) (i : Fin (n+1)) : ℂ := i.val

theorem gradient_position (n : ℕ) : gradient (position n) = fun _ => -1 := by
  funext i
  simp [gradient, position]

theorem msd (ht : U (∑ i, Q i) = ∑ i, Q i) :
    ‖U (profile Q (position n)) - profile Q (position n)‖^2 =
      ∑ i, ∑ j, ((i.val : ℝ) - j.val)^2 * (⟪Q i, U (Q j) - Q j⟫_ℂ).re := by
  unfold position
  simpa only [Complex.ofReal_natCast] using spatial_moment ht (fun i => (i.val : ℝ))

end Chain

end Mbl.Transport
