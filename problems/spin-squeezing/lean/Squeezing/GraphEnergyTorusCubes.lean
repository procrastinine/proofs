module

public import Squeezing.GraphEnergyTorusGibbs

@[expose] public section

/-!
# The marginal normalizing mass diverges

Use nested coordinate cubes on the positive side of the origin.
Every doubling gives a fresh set of sites whose total contribution
to the inverse-dimension power law is bounded below uniformly.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open Filter
variable {d L m k : ℕ}

def initial (L m : ℕ) := univ.filter fun x : Fin L => x.val < m

def cube (d L m : ℕ) := Fintype.piFinset fun _ : Fin d => initial L m

theorem initial_card (hm : m ≤ L) : (initial L m).card = m := by
  have hh : (initial L m).image Fin.val = range m := by
    ext i
    constructor
    · intro hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp ha).2
    intro hi
    have ht := mem_range.mp hi
    exact mem_image.mpr ⟨⟨i,ht.trans_le hm⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  rw [←card_image_of_injective _ Fin.val_injective,hh,card_range]

theorem cube_card (d : ℕ) (hm : m ≤ L) : (cube d L m).card = m^d := by
  rw [cube,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,initial_card hm]

theorem cube_mono (d L : ℕ) (hm : m ≤ k) : cube d L m ⊆ cube d L k := by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2).trans_le hm⟩

theorem cube_radius {x : Point d L} (hx : x ∈ cube d L m) :
    radius x ≤ d*(m:ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hh : ∑ i, (step (x i):ℝ)^2 ≤ ∑ _i : Fin d, (m:ℝ)^2 := by
    apply sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      ((min_le_left _ _).trans ((mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2).le)) 2
  refine hh.trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d)
    (sq_nonneg _)

variable [NeZero L]

theorem cube_layer (hd : 0 < d) (hm : 0 < m) (hL : 2*m ≤ L) :
    lower d d ≤ ∑ x ∈ cube d L (2*m) \ cube d L m, weight d x := by
  let S := cube d L (2*m) \ cube d L m
  have hh : ((2*m:ℕ):ℝ)^d ≤ 2*(S.card:ℝ) := by
    have hu := card_sdiff_add_card_eq_card (cube_mono d L (show m ≤ 2*m by omega))
    change S.card + _ = _ at hu
    rw [cube_card d (show m ≤ L by omega),cube_card d hL] at hu
    have hs : 2*m^d ≤ (2*m)^d := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow hd.ne' 2)
    exact_mod_cast (show (2*m)^d ≤ 2*S.card by omega)
  have hw (x : Point d L) (hx : x ∈ S) :
      (d:ℝ)^(-(d:ℝ))/((2*m:ℕ):ℝ)^d ≤ weight d x := by
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hx
    have h0 : x ≠ 0 := by
      rintro rfl
      apply hout
      exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,hm⟩
    rw [weight,ite_eq_right h0]
    have ht := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (radius_lower h0))
      (cube_radius hin) (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) d))
    rwa [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.rpow_neg (Nat.cast_nonneg (α:=ℝ) (2*m)),Real.rpow_natCast,←div_eq_mul_inv] at ht
  apply le_trans _ (sum_le_sum hw)
  rw [sum_const,nsmul_eq_mul,lower]
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  field_simp
  linarith only [hh]

theorem cube_mass (hd : 0 < d) (h : 2^k ≤ L) :
    k*lower d d ≤ ∑ x ∈ cube d L (2^k), weight d x := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun x _ => weight_nonneg _ _
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
    rw [pow_succ'] at h
    have hs := cube_mono d L (show 2^k ≤ 2*2^k by omega)
    rw [←sum_sdiff hs]
    linarith only [ih (by omega),cube_layer hd (by positivity : 0 < 2^k) h]

theorem mass_grows {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hd : 0 < d)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun k => mass d (L k) d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨a,ha⟩ := exists_nat_gt (B/lower d d)
  filter_upwards [hL.eventually (eventually_ge_atTop (2^a))] with k hk
  exact (((div_lt_iff₀ (lower_pos hd d)).mp ha).le.trans (cube_mass hd hk)).trans
    (sum_le_univ_sum_of_nonneg (weight_nonneg d))

end Squeezing.GraphEnergy.Torus
