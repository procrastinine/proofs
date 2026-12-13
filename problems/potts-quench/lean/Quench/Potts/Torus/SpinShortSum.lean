module

public import Quench.Potts.Torus.SpinContactAverage

/-!
# Power estimates summable along a row

Summing from the contact rather than away from it gives a
bound uniform in the circumference for the normalized average.
A small loss of exponent converts a bound linear in the displacement
to an integrable modulus.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.SpinTorus

open Real

variable {n d k : ℕ} {u a x y b : ℝ}

theorem circular_sum [NeZero n] (hu : 0 ≤ u) (hu' : u < 1) :
    (∑ p : Fin n, ((n:ℝ)/(span p+1:ℕ))^u) ≤ 2/(1-u) * n := by
  let F (k : ℕ) := ((n:ℝ)/(k+1:ℕ))^u
  have hf : Antitone F := by
    intro a b hab
    unfold F
    gcongr
  refine (span_sum (n := n) hf (fun _ => by unfold F;positivity)).trans ?_
  have he (p : Fin n) : F p.val = (n:ℝ)^u * ((p.val+1:ℕ):ℝ)^(-u) := by
    unfold F
    rw [rpow_neg (by positivity),div_rpow (by positivity) (by positivity)]
    ring
  simp only [he,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => (↑(k+1:ℕ):ℝ)^(-u))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (contact_sum hu hu' n) (by positivity : 0 ≤ (n:ℝ)^u)) zero_le_two).trans_eq ?_
  rw [← mul_div_assoc,← rpow_add (by exact_mod_cast NeZero.pos n),
    add_sub_cancel,Real.rpow_one]
  ring

theorem contact_interpolate (hn : 0 < n) (hk : 0 < k) (hu : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (h : x ≤ b*((n:ℝ)/k)^hu) (h' : x ≤ (d:ℝ)/k * (b*((n:ℝ)/k)^hu)) :
    x ≤ (b * ((d:ℝ)/n)^a) * ((n:ℝ)/k)^(hu+a) := by
  have h₁ : x ≤ ((d:ℝ)/k)^a * (b*((n:ℝ)/k)^hu) := by
    rcases le_total (d:ℝ) k with hd|hd
    · refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Real.self_le_rpow_of_le_one (by positivity)
        ((div_le_one (by positivity)).mpr hd) ha'
    refine h.trans (le_mul_of_one_le_left (by positivity) (one_le_rpow ?_ ha))
    exact (one_le_div (by positivity)).mpr hd
  refine h₁.trans_eq ?_
  rw [show (d:ℝ)/k = d/n*((n:ℝ)/k) by field_simp,mul_rpow (by positivity) (by positivity),
    rpow_add (by positivity)]
  ring

end Quench.Potts.SpinTorus
end
