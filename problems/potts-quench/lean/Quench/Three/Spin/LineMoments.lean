module

public import Quench.Three.Spin.LineExponential

/-!
# Moments of a finite spin interval inside an arbitrary torus

All powers have the same cost in the ratio of the period to
the support. The exponent may be chosen below one, which keeps
the contribution of overlapping time intervals summable.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Filter Topology Real Heat SpinTorus FK
open Quench.Potts.Three.Modular

local notation "A" => meanSpin normalization
local notation "w₀" => SpinTorus.weight (SpinTorus.scale normalization) (bond Spectral.ell)
local notation "ζ₀" => (9/10:ℝ)

variable {f : Colour → ℝ} {n m j : ℕ}

def aspectFactor (n m : ℕ) := exp (penalty Colour * ((m:ℝ)/n + n/m))

theorem aspectFactor_pos (n m : ℕ) : 0 < aspectFactor n m := exp_pos _

theorem aspectFactor_symm (n m : ℕ) : aspectFactor n m = aspectFactor m n := by
  rw [aspectFactor,aspectFactor,add_comm]

theorem growth_aspect (hn : 0 < n) (m : ℕ) :
    growth Colour normalization n ^ (m-n) ≤ aspectFactor n m := by
  refine (growth_upper calibrated hn (m-n)).trans (exp_le_exp.mpr ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m n)) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))) (penalty_nonneg _)

theorem line_restrict [NeZero n] [NeZero m] (f : Colour → ℝ) (s : ℝ)
    (hj : 0 < j) (h : j ≤ min n m) :
    rectField normalization f n m j 1 s ≤
      aspectFactor n m * rectField normalization f (min n m) (min n m) j 1 s := by
  rcases le_total n m with hn|hm
  · rw [min_eq_left hn]
    exact (rectField_shorten calibrated f 1 s hj (h.trans (min_le_left _ _)) hn).trans
      (mul_le_mul_of_nonneg_right (growth_aspect (NeZero.pos _) _)
        (rectField_nonneg calibrated _ _ _ _))
  rw [min_eq_right hm,rectField_swap (m := m) (n := n),aspectFactor_symm]
  refine (rectField_shorten calibrated f j s Nat.one_pos (NeZero.pos m) hm).trans ?_
  rw [rectField_swap (m := m) (n := m) (j := 1)]
  exact mul_le_mul_of_nonneg_right (growth_aspect (NeZero.pos _) _)
    (rectField_nonneg calibrated _ _ _ _)

theorem line_tail (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ s M : ℝ, 0 < s ∧ 0 < M ∧ ∀ (n m j : ℕ), ∀ [NeZero n] [NeZero m],
      0 < j → j ≤ min n m → ∀ t, |t| = s →
      rectField normalization f n m j 1 (t/√(A f j)) ≤
        M * aspectFactor n m * (((min n m:ℕ):ℝ)/j)^ζ₀ := by
  obtain ⟨s,T,hs,hT,ht⟩ := line_exponential hf hv
  obtain ⟨W,hw,hW⟩ := rectField_power calibrated (by norm_num : 0 ≤ ζ₀)
    (by linarith [pi_lt_d2] : 2*(2*π/15) < ζ₀) vacuum_limit
  refine ⟨s,W*T,hs,by positivity,fun n m j _ _ hj hn t he => ?_⟩
  have hh : rectField normalization f j j j 1 (t/√(A f j)) ≤ T := by
    rcases le_total 0 t with hp|hp
    · rw [abs_of_nonneg hp] at he
      rw [he]
      exact (ht j hj).1
    rw [abs_of_nonpos hp] at he
    rw [neg_eq_iff_eq_neg.mp he]
    exact (ht j hj).2
  refine (line_restrict f _ hj hn).trans ?_
  have ha := aspectFactor_pos n m
  refine (mul_le_mul_of_nonneg_left
    ((hW f j 1 j _ _ hj Nat.one_pos le_rfl hj hn).trans
       (mul_le_mul_of_nonneg_left hh (by positivity))) ha.le).trans_eq ?_
  ring

theorem tail_power (k : ℕ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (x : ℝ) :
    |x|^k ≤ (k.factorial:ℝ) / s^k * b^k *
      (exp (s/b*x) + exp (-s/b*x)) := by
  have h := pow_div_factorial_le_exp (s/b*|x|) (by positivity) k
  have he : exp (s/b*|x|) ≤ exp (s/b*x) + exp (-s/b*x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx];exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hx,mul_neg,← neg_mul,neg_div];exact le_add_of_nonneg_left (exp_pos _).le
  have hh := h.trans he
  rw [div_le_iff₀ (by positivity),mul_pow,div_pow,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans (hh.trans_eq (by ring))

theorem line_moment (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n m j : ℕ), ∀ [NeZero n] [NeZero m],
      0 < j → j ≤ min n m →
      (∑ x : Fin m → Fin n → Colour, w₀ x * |Heat.sample j (Heat.sample 1 f) x|^k) ≤
        M * aspectFactor n m * (((min n m:ℕ):ℝ)/j)^ζ₀ * (√(A f j))^k := by
  obtain ⟨s,T,hs,hT,ht⟩ := line_tail hf hv
  refine ⟨k.factorial / s^k * (T+T),by positivity,fun n m j _ _ hj hn => ?_⟩
  have hh := ht n m j hj hn s (abs_of_pos hs)
  have hh' := ht n m j hj hn (-s) (by rw [abs_neg,abs_of_pos hs])
  let D := k.factorial / s^k * (√(A f j))^k
  have hD : 0 ≤ D := by unfold D;positivity
  let X := fun x : Fin m → Fin n → Colour => Heat.sample j (Heat.sample 1 f) x
  have hb := Real.sqrt_pos_of_pos (mean_pos hf hv hj)
  refine (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (tail_power k hs hb (X x))
      (weight_nonneg _ (bond_dual calibrated) (bond_pos calibrated.ang calibrated.acute) x)).trans ?_
  rw [rectField_eq] at hh hh'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add hh hh') hD).trans_eq
    (by unfold D;ring))
  simp only [D,X,mul_add,sum_add_distrib,mul_sum]
  exact le_of_eq (by congr 1 <;> exact sum_congr rfl fun _ _ => by ring)

end Quench.Potts.Three.Magnetic
