module

public import Squeezing.GraphEnergyTorusProfile
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-!
# Dyadic shell bounds

A shell from r to 2r has at most (8r)^d lattice points. Its total
weight is therefore at most 8^d times r raised to d minus the power
law exponent. Iterating from radius one gives a geometric series.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

variable {d L : ℕ} [NeZero L] {p r : ℝ}

def inside (d L : ℕ) [NeZero L] (p r : ℝ) :=
  ∑ x ∈ ball d L r, weight p x

theorem inside_full (p : ℝ) (hr : (d:ℝ)*L ≤ r) :
    mass d L p = inside d L p r := by
  have hb : ball d L r = univ := by
    exact eq_univ_of_forall (fun x => mem_filter.mpr ⟨mem_univ _,(radius_upper x).trans hr⟩)
  rw [inside,hb,mass]

theorem inside_one (d L : ℕ) [NeZero L] (hp : 0 ≤ p) :
    inside d L p 1 ≤ (8:ℝ)^d := by
  have hh := sum_le_sum (s:=ball d L 1) fun x _ => weight_le_one hp x
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans ((ball_size d L (le_refl 1)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _))

theorem shell (d L : ℕ) [NeZero L] (hp : 0 ≤ p) (hr : 1 ≤ r) :
    inside d L p (2*r) - inside d L p r ≤ (8:ℝ)^d*r^((d:ℝ)-p) := by
  have h₀ := zero_lt_one.trans_le hr
  have h₂ : 1 ≤ 2*r := by linarith
  have hb : ball d L r ⊆ ball d L (2*r) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (by linarith)⟩
  let F := ball d L (2*r) \ ball d L r
  have hh : ∀ x ∈ F, weight p x ≤ r^(-p) := by
    intro x hx
    by_cases h : x = 0
    · rw [h,weight_zero]; positivity
    have hm : r ≤ radius x := le_of_not_ge fun ht =>
      (Finset.mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,ht⟩)
    rw [weight,ite_eq_right h]
    exact Real.rpow_le_rpow_of_nonpos h₀ hm (neg_nonpos.mpr hp)
  rw [inside,inside,←sum_sdiff_eq_sub hb]
  have hc : (F.card:ℝ) ≤ (4*(2*r))^d :=
    le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset)) (ball_size d L h₂)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ r^(-p))).trans_eq ?_
  rw [show 4*(2*r)=8*r by ring,mul_pow,sub_eq_add_neg,Real.rpow_add h₀,Real.rpow_natCast,
    mul_assoc]

def ratio (d : ℕ) (p : ℝ) := (2:ℝ)^((d:ℝ)-p)

theorem dyadic (d L : ℕ) [NeZero L] (hp : 0 ≤ p) (n : ℕ) :
    inside d L p (2^n) ≤ (8:ℝ)^d * (1+∑ k ∈ range n, (ratio d p)^k) := by
  induction n with
  | zero => simpa using inside_one d L hp
  | succ n ih =>
    have hh := shell d L hp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n))
    have he : (((2:ℝ)^n)^((d:ℝ)-p)) = (ratio d p)^n := by
      rw [ratio,←Real.rpow_natCast_mul (by norm_num),mul_comm,
        Real.rpow_mul_natCast (by norm_num)]
    rw [he] at hh
    rw [pow_succ',sum_range_succ]
    linarith only [ih,hh]

def depth (d L : ℕ) := Nat.clog 2 (d*L)

omit [NeZero L] in
theorem depth_lower (d L : ℕ) : (d:ℝ)*L ≤ 2^(depth d L) := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (d*L)

omit [NeZero L] in
theorem depth_upper (hd : 0 < d) (hL : 2 ≤ L) : (2:ℝ)^(depth d L) ≤ 2*d*L := by
  have h : 1 < d*L := lt_of_lt_of_le (show 1<L from hL) (Nat.le_mul_of_pos_left L hd)
  have hn : 0 < depth d L := Nat.clog_pos (by decide) h
  have hh : (2:ℝ)^(depth d L).pred < d*L := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 h
  have he : (2:ℝ)^depth d L = 2*(2:ℝ)^(depth d L).pred := by
    rw [←pow_succ',show (depth d L).pred + 1 = depth d L from Nat.succ_pred_eq_of_pos hn]
  rw [he]
  linarith only [hh]

theorem mass_dyadic (d L : ℕ) [NeZero L] (hp : 0 ≤ p) :
    mass d L p ≤ (8:ℝ)^d * (1+∑ k ∈ range (depth d L), (ratio d p)^k) := by
  rw [inside_full p (depth_lower d L)]
  exact dyadic d L hp _

end Squeezing.GraphEnergy.Torus
