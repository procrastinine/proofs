module

public import Squeezing.DiffuseThermalWindow

@[expose] public section

/-!
# Existence and uniqueness of the nonnegative product input at a Gibbs energy
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}
open Layer.Thermal
open Velocity.Pointer hiding slope
variable {u v x b : ℝ} {T : Mat N}
variable {B m a : ℝ}
open HybridGibbs

open QuarticThermal.Distance

def prepare (T : Mat N) (J Jz β : ℝ) := Real.sqrt (4 * energyRadius T J Jz β)

theorem strict_cooling (ht : Regular T 0) (hn : 0 < N) (hJ : 0 < J) (hj : Jz < J) :
    StrictAnti (gibbs (xxz 0 J Jz T) (xxz 0 J Jz T)) := by
  let H := xxz 0 J Jz T
  obtain ⟨b,E,he⟩ := eigenbasis H (ferro_symm _ _ _)
  let : NeZero (2^N) := ⟨by positivity⟩
  have hfun : gibbs H H = fun s => avg (boltzmann E s) E := by
    funext s
    rw [gibbs_diagonal H H s b E he]
    simp_rw [level_expval _ _ _ (b.norm_eq_one _) (he _)]
    rfl
  obtain ⟨t,⟨_,hg⟩,_⟩ := finite_crossing ht hn hJ hj one_ne_zero (abs_one.le)
  have hh : gibbs H H t ≠ gibbs H H 0 := by
    change gibbs (xxz 0 J Jz T) (xxz 0 J Jz T) _ ≠ gibbs (xxz 0 J Jz T) (xxz 0 J Jz T) _
    rw [hg,product_energy ht,infinite_temperature ht]
    exact ne_of_lt (by rw [neg_mul,neg_mul,neg_div];exact neg_neg_of_pos (by positivity))
  change StrictAnti (gibbs H H)
  rw [hfun] at hh ⊢
  exact law_strict E hh

theorem prepare_spec (ht : Regular T 0) (hn : 0 < N)
    (hJ : 0 < J) (hj : Jz < J) (hβ : 0 < β) :
    0 < prepare T J Jz β ∧ ∀ p, 0 ≤ p → (Exact T J Jz β p ↔ p = prepare T J Jz β) := by
  have hh := strict_cooling ht hn hJ hj hβ
  rw [infinite_temperature ht] at hh
  have hq : 0 < 4 * energyRadius T J Jz β := by
    unfold energyRadius
    rw [neg_div,neg_mul]
    exact mul_pos (by norm_num) (div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hh))
      (by positivity))
  have hp := Real.sqrt_pos.mpr hq
  refine ⟨hp,fun p h => ?_⟩
  rw [Exact,product_energy ht,←sq_eq_sq₀ h (show 0 ≤ prepare T J Jz β from hp.le),prepare,
    Real.sq_sqrt hq.le,energyRadius]
  field_simp
  constructor <;> intro he <;> linarith only [he]

theorem prepare_below_one (ht : Regular T 0) (hn : 0 < N)
    (hJ : 0 < J) (hj : Jz < J) (hβ : 0 < β)
    (he : -J/8 < gibbs (xxz 0 J Jz T) (xxz 0 J Jz T) β / N) :
    prepare T J Jz β < 1 := by
  obtain ⟨hp,hq⟩ := prepare_spec ht hn hJ hj hβ
  have hh := (hq _ hp.le).mpr rfl
  unfold Exact at hh
  rw [←hh,product_energy ht] at he
  rw [lt_div_iff₀ (by positivity)] at he
  rw [←sq_lt_sq₀ hp.le zero_le_one,one_pow]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (N:ℝ)*J by positivity)
  linarith only [he]

variable {γ : ℕ → ℝ}

theorem preparation (g : Diffuse P c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) :
    ∀ᶠ i in atTop, let p := prepare (P i) J Jz (γ i)
      0 < p ∧ p < 1 ∧ Exact (P i) J Jz (γ i) p ∧
        ∀ s, 0 ≤ s → (Exact (P i) J Jz (γ i) s ↔ s=p) := by
  have hJ := hz.trans_lt hj
  have hB : 0 < β+1 := by positivity
  obtain ⟨m,hm⟩ := phase_exists (half_pos (mul_pos hB hJ))
  have hv : -J/8 < -J*m^2/2 := by
    have hl := (sq_lt_sq₀ hm.bounds.1 (show (0:ℝ) ≤ 1/2 by norm_num)).mpr hm.bounds.2
    linarith only [mul_lt_mul_of_pos_left hl hJ]
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0),
    hγ.eventually_const_lt hβ,hγ.eventually_le_const (lt_add_one β),
    (g.energy hm hB hz hj.le).eventually_const_lt hv] with i hi hn hp hu he
  have hx := he.trans_le (div_le_div_of_nonneg_right
    (energy_antitone (ferro_symm _ _ _) hu) (Nat.cast_nonneg _))
  obtain ⟨h₁,h₂⟩ := prepare_spec hi hn hJ hj hp
  exact ⟨h₁,prepare_below_one hi hn hJ hj hp hx,(h₂ _ h₁.le).mpr rfl,h₂⟩

end Squeezing.DiffuseSpin
