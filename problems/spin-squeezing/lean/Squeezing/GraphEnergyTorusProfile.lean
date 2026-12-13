module

public import Squeezing.GraphEnergyTorus

@[expose] public section

/-!
# Normalization of a power law on the torus

We use the same kernel at every site. Its first moment normalizes
the stochastic matrix and its second moment gives the exact squared
Frobenius norm. The labelling of the sites by consecutive integers
can be arbitrary.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

variable {N d L : ℕ} [NeZero L] {p : ℝ}

def weight (p : ℝ) (x : Point d L) : ℝ := if x = 0 then 0 else radius x ^ (-p)

def mass (d L : ℕ) [NeZero L] (p : ℝ) := ∑ x : Point d L, weight p x

def profile (e : Fin N ≃ Point d L) (p : ℝ) : Mat N :=
  Matrix.of fun i j => weight p (e i - e j) / mass d L p

theorem weight_zero (p : ℝ) : weight p (0 : Point d L) = 0 := by simp [weight]

theorem weight_nonneg (p : ℝ) (x : Point d L) : 0 ≤ weight p x := by
  by_cases h : x = 0
  · rw [h,weight_zero]
  rw [weight,ite_eq_right h]
  exact Real.rpow_nonneg (zero_le_one.trans (radius_lower h)) _

theorem weight_neg (p : ℝ) (x : Point d L) : weight p (-x) = weight p x := by
  simp only [weight,neg_eq_zero,radius_neg]

theorem weight_square (p : ℝ) (x : Point d L) : (weight p x)^2 = weight (2*p) x := by
  by_cases h : x = 0
  · rw [h,weight_zero,weight_zero]; norm_num
  rw [weight,weight,ite_eq_right h,ite_eq_right h,←Real.rpow_mul_natCast
    (zero_le_one.trans (radius_lower h))]
  push_cast
  ring_nf

theorem weight_le_one (hp : 0 ≤ p) (x : Point d L) : weight p x ≤ 1 := by
  by_cases h : x = 0
  · rw [h,weight_zero]; exact zero_le_one
  rw [weight,ite_eq_right h]
  exact Real.rpow_le_one_of_one_le_of_nonpos (radius_lower h) (neg_nonpos.mpr hp)

theorem weight_lower (hp : 0 ≤ p) {x : Point d L} (hx : x ≠ 0) :
    ((d:ℝ)*L)^(-p) ≤ weight p x := by
  rw [weight,ite_eq_right hx]
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (radius_lower hx))
    (radius_upper x) (neg_nonpos.mpr hp)

omit [NeZero L] in
theorem side_pos (hL : 2 ≤ L) : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)

omit [NeZero L] in
theorem count_two (hd : 0 < d) (hL : 2 ≤ L) : 2 ≤ L^d :=
  hL.trans (Nat.le_self_pow hd.ne' L)

def lower (d : ℕ) (p : ℝ) := (d:ℝ)^(-p)/2

theorem lower_pos (hd : 0 < d) (p : ℝ) : 0 < lower d p := by
  unfold lower
  positivity

theorem mass_lower (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p) :
    lower d p * (L:ℝ)^((d:ℝ)-p) ≤ mass d L p := by
  let c := ((d:ℝ)*L)^(-p)
  have hh : ∀ x : Point d L, c-(if x = 0 then c else 0) ≤ weight p x := by
    intro x
    by_cases hx : x = 0
    · rw [hx,weight_zero]; simp
    rw [ite_eq_right hx,sub_zero]
    exact weight_lower hp hx
  have ht := sum_le_sum (s:=univ) fun x _ => hh x
  rw [sum_sub_distrib,sum_const,card_univ,point_card,nsmul_eq_mul,Nat.cast_pow,
    sum_ite_eq',ite_eq_left (mem_univ _)] at ht
  refine le_trans ?_ ht
  have hN : 2 ≤ (L:ℝ)^d := by exact_mod_cast count_two hd hL
  have hL' := side_pos hL
  have he : lower d p * (L:ℝ)^((d:ℝ)-p) = (L:ℝ)^d/2*c := by
    rw [lower,sub_eq_add_neg,Real.rpow_add hL',Real.rpow_natCast]
    unfold c
    rw [Real.mul_rpow (Nat.cast_nonneg _) hL'.le]
    ring
  rw [he]
  have hc : 0 ≤ c := by unfold c; positivity
  linarith only [mul_le_mul_of_nonneg_right hN hc]

theorem mass_pos (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p) : 0 < mass d L p :=
  lt_of_lt_of_le (mul_pos (lower_pos hd _) (Real.rpow_pos_of_pos (side_pos hL) _))
    (mass_lower hd hL hp)

theorem profile_apply (e : Fin N ≃ Point d L) (p : ℝ) (i j : Fin N) :
    profile e p i j = weight p (e i-e j) / mass d L p := rfl

theorem profile_symm (e : Fin N ≃ Point d L) (p : ℝ) : (profile e p).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply,profile_apply,profile_apply,←neg_sub (e i) (e j),weight_neg]

theorem profile_hollow (e : Fin N ≃ Point d L) (p : ℝ) (i : Fin N) :
    profile e p i i = 0 := by rw [profile_apply,sub_self,weight_zero,zero_div]

theorem row_mass (e : Fin N ≃ Point d L) (p : ℝ) (i : Fin N) :
    ∑ j, weight p (e i - e j) = mass d L p :=
  Fintype.sum_equiv (e.trans (Equiv.subLeft (e i))) _ (weight p) (fun _ => rfl)

theorem profile_rows (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p)
    (i : Fin N) : ∑ j, profile e p i j = 1 := by
  simp only [profile_apply,←sum_div,row_mass,div_self (mass_pos hd hL hp).ne']

theorem profile_frob (e : Fin N ≃ Point d L) (p : ℝ) :
    frob (profile e p) = N*mass d L (2*p) / (mass d L p)^2 := by
  simp only [frob,profile_apply,div_pow,weight_square,←sum_div,row_mass,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end Squeezing.GraphEnergy.Torus
