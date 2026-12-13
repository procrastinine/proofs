module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# A square-root mesh and uniform sums of Gaussian weights

The same mesh works for the radial field and the preparation angles.
A telescoping estimate for $x/(1+|x|)$ controls Gaussian sums at any
center, including centers between two mesh points.
-/

noncomputable section
namespace Squeezing.ProductEnergy

def steps (N : ℕ) := Nat.sqrt N + 1

instance (N : ℕ) : NeZero (steps N) := ⟨Nat.succ_ne_zero _⟩

def mesh (N : ℕ) (i : Fin (steps N)) := (i.val:ℝ)/(steps N:ℝ)

theorem steps_pos (N : ℕ) : 0 < (steps N:ℝ) := by unfold steps; positivity

theorem steps_lower (N : ℕ) : (N:ℝ) < (steps N:ℝ)^2 := by
  exact_mod_cast Nat.lt_succ_sqrt' N

theorem steps_upper {N : ℕ} (hN : 0 < N) : (steps N:ℝ)^2 ≤ 4*(N:ℝ) := by
  have hh : 1 ≤ (Nat.sqrt N:ℝ) := by
    exact_mod_cast Nat.le_sqrt.mpr (show 1*1 ≤ N from hN)
  have hu : (Nat.sqrt N:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  rw [steps,Nat.cast_add,Nat.cast_one]
  nlinarith only [hh,hu,sq_nonneg ((Nat.sqrt N:ℝ)-1)]

theorem mesh_bounds (N : ℕ) (i : Fin (steps N)) : 0 ≤ mesh N i ∧ mesh N i < 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (steps_pos _).le,(div_lt_one (steps_pos _)).mpr
    (Nat.cast_lt.mpr i.isLt)⟩

theorem mesh_close (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    ∃ i : Fin (steps N), mesh N i ≤ x ∧ x-mesh N i ≤ 1/(steps N:ℝ) := by
  have hs := steps_pos N
  have hp := mul_nonneg hx hs.le
  let i : Fin (steps N) := ⟨⌊x*steps N⌋₊,(Nat.floor_lt hp).mpr (mul_lt_of_lt_one_left hs hu)⟩
  refine ⟨i,(div_le_iff₀ hs).mpr (Nat.floor_le hp),?_⟩
  rw [mesh,le_div_iff₀ hs,sub_mul,div_mul_cancel₀ _ hs.ne']
  change x*steps N - ⌊x*steps N⌋₊ ≤ (1:ℝ)
  linarith only [Nat.lt_floor_add_one (x*steps N)]

def ramp (x : ℝ) := x/(1+|x|)

theorem ramp_bound (x : ℝ) : |ramp x| ≤ 1 := by
  rw [ramp,abs_div,abs_of_pos (by positivity : 0 < 1+|x|)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem ramp_difference (x : ℝ) {u : ℝ} (hu : 0 < u) (hl : u ≤ 1) :
    u/(1+x^2) ≤ 4*(ramp (x+u)-ramp x) := by
  have h : 0 ≤ (x+u)*|x| - x*|x+u| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (add_nonneg h hu.le)]
      exact sub_nonneg.mpr (mul_comm _ _).le
    rcases le_total (x+u) 0 with k|k
    · rw [abs_of_nonpos h,abs_of_nonpos k]
      exact le_of_eq (by ring)
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg _)).trans
      (mul_nonneg k (abs_nonneg _)))
  have hb : (1+|x+u|)*(1+|x|) ≤ 4*(1+x^2) := by
    calc
      _ ≤ (2+|x|)*(1+|x|) := by
        have he := abs_add_le x u
        rw [abs_of_pos hu] at he
        exact mul_le_mul_of_nonneg_right (by linarith only [he,hl]) (by positivity)
      _ ≤ _ := by nlinarith only [sq_abs x,sq_nonneg (|x|-1/2)]
  calc
    _ ≤ 4 * (u/((1+|x+u|)*(1+|x|))) := by field_simp; exact hb.trans_eq (mul_comm _ _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
      rw [ramp,ramp,div_sub_div _ _ (by positivity) (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)

theorem sum_ramp (n : ℕ) (x : ℝ) {u : ℝ} (hu : 0 < u) (hl : u ≤ 1) :
    ∑ i : Fin n, u/(1+(i.val*u-x)^2) ≤ 8 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => u/(1+(i*u-x)^2))]
  let f k := ramp ((k:ℕ)*u-x)
  calc
    _ ≤ ∑ i ∈ Finset.range n, 4*(f (i+1)-f i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show f (i+1) = ramp (i*u-x+u) by
        unfold f; rw [Nat.cast_succ]; congr 1; ring]
      exact ramp_difference _ hu hl
    _ ≤ 8 := by
      rw [←Finset.mul_sum,Finset.sum_range_sub]
      have ha : f n ≤ 1 := (abs_le.mp (ramp_bound _)).2
      have hb : -1 ≤ f 0 := (abs_le.mp (ramp_bound _)).1
      linarith only [ha,hb]

theorem gaussian_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Real.exp (-(c*x^2)) ≤ (1+1/c)/(1+x^2) := by
  rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  field_simp
  nlinarith only [sq_nonneg (c*x)]

theorem gaussian_sum (n : ℕ) (x : ℝ) {u c : ℝ} (hu : 0 < u) (hl : u ≤ 1) (hc : 0 < c) :
    ∑ i : Fin n, Real.exp (-(c*(i.val*u-x)^2)) ≤ 8*(1+1/c)/u := by
  calc
    _ ≤ ∑ i : Fin n, (1+1/c)/u*(u/(1+(i.val*u-x)^2)) := by
      refine Finset.sum_le_sum fun i _ => (gaussian_le hc _).trans_eq ?_
      field_simp
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_ramp n x hu hl) (by positivity :
        0 ≤ (1+1/c)/u)).trans_eq (by ring)

theorem mesh_gaussian {N : ℕ} (hN : 0 < N) (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ∑ i : Fin (steps N), Real.exp (-(c*N*(mesh N i-x)^2)) ≤ 8*(1+4/c) := by
  have hs := steps_pos N
  have he := gaussian_sum (steps N) ((steps N:ℝ)*x) zero_lt_one (le_refl 1)
    (show 0 < c/4 by positivity)
  simp only [mul_one,div_one,one_div_div] at he
  apply le_trans _ he
  refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
  have hh : (i.val:ℝ) - steps N*x = steps N*(mesh N i-x) := by
    rw [mesh,mul_sub,mul_div_cancel₀ _ hs.ne']
  rw [hh,mul_pow,←mul_assoc (c/4)]
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left (steps_upper hN) hc.le]) (sq_nonneg _))

end Squeezing.ProductEnergy
