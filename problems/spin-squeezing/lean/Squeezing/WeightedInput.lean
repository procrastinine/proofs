module

public import Squeezing.WeightedInitial
public import Squeezing.GraphEnergyGaussianContinuity
public import Squeezing.PolarizationProtocol

@[expose] public section

/-!
# One error constant for the full low-polarization interval
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T : Op N} {x s t b z C K : ℝ}

open Layer.Thermal GraphDynamics
open GraphEnergy.Sharp (strength limit rate)
variable {P : Mat N} {J Jz β c m M : ℝ}
open DiffuseSpin (output product_density system_charge system_reflection iso_rot ferro_system)
open ProductCost (Action Transfer)
open Filter OAT CubicTime
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ i, Mat (n i+2)} {p r : ℝ}

open GraphEnergy.Sharp (initialRate)
variable {u : ℝ}

theorem price_continuous (hj : Jz < J) (hc : 0 < c) (hu : 0 < β*J/2) :
    ContinuousAt (fun b => inputPrice J Jz b c) β := by
  have hb : Tendsto (fun b => b) (𝓝 β) (𝓝 β) := tendsto_id
  have hm := ((((hb.mul_const J).div_const 2).const_mul 9).add_const 6)
  exact ((prefactor_tendsto hj hu hc hb hm).const_mul 8).div_const _

theorem inverse_le (hJ : 0 < J) (hp : 0 < p) (hu : u < 1) (hb : p ≤ u) :
    inverseTemp J p ≤ inverseTemp J u := by
  have ha := inverseTemp_phase hJ hp (hb.trans_lt hu)
  have hw := inverseTemp_phase hJ (hp.trans_le hb) hu
  by_contra! h
  have hh := hw.radius_lt ha (by linarith only [mul_lt_mul_of_pos_right h hJ]) (half_pos hp)
  linarith only [hh,hb]

theorem price_ceiling (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c) (hu : 0 < u) (hu' : u < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ p, 0 < p → p ≤ u → inputPrice J Jz (inverseTemp J p) c ≤ A := by
  have hJ := hz.trans_lt hj
  have hlo (p : ℝ) (hp : 0 < p) (hb : p ≤ u) : 4/J ≤ inverseTemp J p :=
    (div_le_iff₀ hJ).mpr (inverseTemp_ordered hJ hp (hb.trans_lt hu')).le
  have hI : (Set.Icc (4/J) (inverseTemp J u)).Nonempty := Set.nonempty_Icc.mpr (hlo u hu le_rfl)
  have hh (b : ℝ) (hb : b ∈ Set.Icc (4/J) (inverseTemp J u)) : 0 < b*J/2 := by
    linarith only [(div_le_iff₀ hJ).mp hb.1]
  have hm : ContinuousOn (fun b => inputPrice J Jz b c) (Set.Icc (4/J) (inverseTemp J u)) :=
    fun b hb => (price_continuous hj hc (hh b hb)).continuousWithinAt
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn hI hm
  exact ⟨_,input_pos hj (hh b hb) hc,fun p hp hpu =>
    hmax (show inverseTemp J p ∈ Set.Icc (4/J) (inverseTemp J u) from
      ⟨hlo p hp hpu,inverse_le hJ hp hu' hpu⟩)⟩

theorem enlarge {n : ℕ} {ρ : Op (n+2)} {p s x y : ℝ} (ht : Transfer ρ p s x) (hb : x ≤ y) :
    Transfer ρ p s y := by
  have hn := size_pos n
  refine ⟨ht.centered,ht.contrast.trans ?_,ht.response.trans ?_,ht.residual.trans ?_⟩ <;>
    gcongr

theorem bounded_product (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    {b : ℕ → ℝ} (hu : 0 < u) (hu' : u < 1) (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ u) :
    ∃ A : ℝ, 0 < A ∧ Polarization.Protocol (n:=n)
      (fun k => output (xxz 0 J Jz (T k)) (b k)) b (J-Jz) (fun k => A*initialRate (T k) (b k)) := by
  obtain ⟨A,hA,ha⟩ := price_ceiling hz hj hc hu hu'
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [g.growing.eventually (eventually_ge_atTop (j+2))] with i hi
    exact Nat.le_of_add_le_add_right hi
  refine ⟨A,hA,hn,hb.mono (fun _ hk => ⟨hk.1,hk.2.trans hu'.le⟩),sub_ne_zero.mpr hj.ne',
    fun _ => ProductEnergy.evolution_continuous _ _,?_⟩
  filter_upwards [g.regular,g.gap,hb] with k h hg hk t _
  have hJ := hz.trans_lt hj
  have h₁ := hk.2.trans_lt hu'
  have hx := initial_transfer h hg hc hz hj (inverseTemp_pos hJ hk.1 h₁)
    (inverseTemp_phase hJ hk.1 h₁) (half_pos hk.1) t
  rw [show 2*(b k/2) = b k by ring] at hx
  exact enlarge hx (mul_le_mul_of_nonneg_right (ha _ hk.1 hk.2) (zero_le_one.trans (Sharp.actual_one _ _)))

end Squeezing.WeightedTorque
