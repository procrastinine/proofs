module

public import Squeezing.LayerConcentration

@[expose] public section

/-!
# A hidden layer of disjoint Ising dimers

The hidden interaction is diagonal. Consecutive pairs of sites have
energy $\kappa \sigma_i\sigma_{i+1}/4$ for signs $\sigma_i=\pm 1$.
We factor the unperturbed Boltzmann weights and explicitly retain the
change of variables from the physical computational basis.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter Exchange
open scoped Topology

variable {n : ℕ}

def step (n : ℕ) := (Real.sqrt (volume n))⁻¹

theorem step_pos (hn : 0 < n) : 0 < step n := by
  have := volume_pos hn
  unfold step
  positivity

theorem step_sq (n : ℕ) : step n ^ 2 = 1 / volume n := by
  have h : 0 ≤ volume n := by unfold volume; positivity
  rw [step,inv_pow,Real.sq_sqrt h,one_div]

theorem step_scale (hn : 0 < n) : volume n * step n ^ 2 = 1 := by
  rw [step_sq,mul_one_div_cancel (volume_pos hn).ne']

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp volume_grows)

namespace Dimer

abbrev Pair := Bool × Bool
abbrev Words (n : ℕ) := Fin n → Pair

def site (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

def pairs (n : ℕ) : Config (2*n) ≃ Words n :=
  ((Equiv.arrowCongr (site n).symm (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv Bool))

theorem pairs_apply (x : Config (2*n)) (i : Fin n) :
    pairs n x i = (x (site n (i,0)),x (site n (i,1))) := rfl

theorem site_index (i : Fin n) (j : Fin 2) : (site n (i,j)).val = 2*i.val + j.val := by
  change j.val+2*i.val = _
  omega

def sign (u : Bool) : ℝ := if u then 1 else -1

def amount (y : Pair) := (sign y.1 + sign y.2)/2

def bond (κ : ℝ) (y : Pair) := κ*sign y.1*sign y.2/4

def energy (κ : ℝ) (x : Config (2*n)) := ∑ i, bond κ (pairs n x i)

def ell (x : Config (2*n)) := step n * charge x

def nu (κ α : ℝ) := 1 / (2*(1+Real.exp (α*κ/2)))

def meanBond (κ α : ℝ) := κ * (nu κ α - 1/4)

def partition (κ α : ℝ) := 2*Real.exp (-(α*κ)/4)*(1+Real.exp (α*κ/2))

def prob (κ α : ℝ) (y : Pair) := if y.1 = y.2 then nu κ α else 1/2 - nu κ α

def law (κ α : ℝ) (y : Words n) := ∏ i, prob κ α (y i)

def weight (κ α : ℝ) (x : Config (2*n)) := law κ α (pairs n x)

theorem charge_sum (x : Config (2*n)) : charge x = ∑ i, amount (pairs n x i) := by
  change (∑ i, sign (x i))/2 = _
  rw [←(site n).sum_comp (fun i => sign (x i)),Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  rfl

theorem nu_pos (κ α : ℝ) : 0 < nu κ α := by unfold nu; positivity

theorem nu_lt (κ α : ℝ) : nu κ α < 1/2 := by
  rw [nu,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_pos (α*κ/2)]

theorem nu_continuous (κ : ℝ) : Continuous (nu κ) := by
  unfold nu
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  positivity

theorem mean_eq (κ α : ℝ) : meanBond κ α = -κ/4*Real.tanh (α*κ/4) := by
  have he : Real.exp (α*κ/2) = Real.exp (α*κ/4) / Real.exp (-(α*κ/4)) := by
    rw [←Real.exp_sub]
    congr 1
    ring
  rw [meanBond,nu,Real.tanh_eq,he]
  field_simp
  ring

theorem partition_pos (κ α : ℝ) : 0 < partition κ α := by unfold partition; positivity

theorem prob_pos (κ α : ℝ) (y : Pair) : 0 < prob κ α y := by
  rw [prob]
  split_ifs
  · exact nu_pos κ α
  · exact sub_pos.mpr (nu_lt κ α)

theorem sum_prob (κ α : ℝ) : ∑ y, prob κ α y = 1 := by
  rw [Fintype.sum_prod_type]
  simp [prob]
  ring

theorem bond_factor (κ α : ℝ) (y : Pair) :
    Real.exp (-α * bond κ y) = partition κ α * prob κ α y := by
  rcases y with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [prob,bond,sign,partition,nu] <;>
    field_simp <;> ring_nf <;> rw [←Real.exp_add] <;> congr 1 <;> ring

theorem law_pos (κ α : ℝ) (y : Words n) : 0 < law κ α y :=
  Finset.prod_pos fun _ _ => prob_pos _ _ _

theorem sum_law (n : ℕ) (κ α : ℝ) : ∑ y : Words n, law κ α y = 1 := by
  unfold law
  rw [←Fintype.prod_sum (fun (_ : Fin n) (y : Pair) => prob κ α y)]
  simp [sum_prob]

theorem weight_pos (κ α : ℝ) (x : Config (2*n)) : 0 < weight κ α x :=
  law_pos _ _ _

theorem sum_weight (n : ℕ) (κ α : ℝ) : ∑ x : Config (2*n), weight κ α x = 1 := by
  rw [←sum_law n κ α]
  exact (pairs n).sum_comp (law κ α)

theorem factor (κ α : ℝ) (x : Config (2*n)) :
    Real.exp (-α * energy κ x) = partition κ α ^ n * weight κ α x := by
  rw [energy,Finset.mul_sum,Real.exp_sum]
  simp_rw [bond_factor]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem fair (κ : ℝ) (x : Config (2*n)) : weight κ 0 x = 1/(2:ℝ)^(2*n) := by
  have he := factor κ 0 x
  have hp : partition κ 0 = 4 := by norm_num [partition]
  rw [neg_zero,zero_mul,Real.exp_zero,hp] at he
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num,eq_div_iff (by positivity),mul_comm]
  exact he.symm

end Dimer
end Squeezing.Layer.Thermal
