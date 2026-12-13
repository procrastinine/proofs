module

public import Squeezing.ChargeLimitFinite
public import Squeezing.ChargeLimitScale
public import Squeezing.ChargeLimitAlignment

@[expose] public section

/-!
# The all-time obstruction for every polarization and charge-preserving unitary
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

variable {a c r l : ℝ}

def slack (a l : ℝ) :=
  a * (Real.log l/l) + loss (l*(Real.exp (-price (threshold a l))/2))^2

theorem loss_decreasing (hx : 0 < x) (hy : x ≤ t) : loss t ≤ loss x := by
  have hh := Real.sqrt_pos.mpr hx
  unfold loss
  gcongr

theorem slack_one (ha : 0 < a) (hb : a < 2) :
    Tendsto (slack a) atTop (𝓝 1) := by
  have ht := tail_top ha hb
  have hg := (tendsto_const_nhds (x:=3)).div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  have hh := (hg.const_add 1).add ((tendsto_const_nhds (x:=1)).div_atTop ht)
  have hx := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul a).add (hh.pow 2)
  rw [mul_zero,add_zero,add_zero,one_pow,zero_add] at hx
  exact hx

theorem finite_scale (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 < p) (hb : p ≤ 1) (hn : 2 ≤ N)
    (d : Centered (evolve U (state N p 0))) (hw : Witness (evolve U (state N p 0)) q)
    (hl : l = N*p^2) (hL : 1 < l) (ha : 0 < a) (hs : (threshold a l + 6)^4 / l ≤ 1) :
    a * Real.log l ≤ q * (N*p^4) * slack a l := by
  have ht := zero_lt_one.trans hL
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr d.size
  have hc : 0 ≤ threshold a l := Real.sqrt_nonneg _
  have hle : l ≤ N := by
    rw [hl]
    exact mul_le_of_le_one_right hN.le (by simpa using pow_le_pow_left₀ hp.le hb 2)
  rw [div_le_iff₀ ht,one_mul] at hs
  have hi := finite hu hz hp hb hn d hw hc (hs.trans hle)
  rw [div_pow,capacity_sq,threshold_sq ha hL,←hl,mul_div_assoc] at hi
  have hq := d.witness_nonnegative hw
  refine hi.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  apply pow_le_pow_left₀ _ _ 2
  · unfold loss
    have hh := mass_nonneg N (threshold a l)
    positivity
  exact loss_decreasing (by positivity) (mul_le_mul_of_nonneg_left
    (lower hN hc (hs.trans hle)) ht.le)

/-- Every coefficient below two is a lower bound once Np² is large enough.
No restriction on time, locality or conservation of the total spin length is imposed. -/
theorem universal (hc : 0 < c) (hc' : c < 2) :
    ∃ L₀ : ℝ, ∀ {N : ℕ} {U : Op N} {p q : ℝ},
      U ∈ unitary (Op N) → Commute U (jz N) → 0 < p → p ≤ 1 → 2 ≤ N →
      L₀ ≤ N*p^2 →
      Witness (evolve U (state N p 0)) q →
      c * Real.log (N*p^2) ≤ q * (N*p^4) := by
  obtain ⟨a,ha,hb⟩ := exists_between hc'
  have hp := hc.trans ha
  have hw := (slack_one hp hb).const_mul c
  rw [mul_one] at hw
  have hh := (eventually_gt_atTop (1:ℝ)).and
    (((fourth_small hp).eventually_le_const zero_lt_one).and (hw.eventually_le_const ha))
  obtain ⟨m,hm⟩ := eventually_atTop.1 hh
  refine ⟨m,?_⟩
  intro n W r y hW hZ hr hr' hn hl hq'
  obtain ⟨V,hv,hz,hd,hf⟩ := align hW hZ hr.le hr' hn
  have hy := hf y hq'
  obtain ⟨h₁,h₂,h₃⟩ := hm _ hl
  have hq := hd.witness_nonnegative hy
  have he := finite_scale hv hz hr hr' hn hd hy rfl h₁ hp h₂
  apply le_of_mul_le_mul_left _ hp
  linear_combination c * he + y * ((n:ℝ)*r^4) * h₃

theorem quench (hc : 0 < c) (hc' : c < 2) :
    ∃ L₀ : ℝ, ∀ {N : ℕ} {H : Op N} {p : ℝ},
      H.toLinearMap.IsSymmetric → Commute H (jz N) →
      0 < p → p ≤ 1 → 2 ≤ N → L₀ ≤ N*p^2 →
      ∀ t q : ℝ, Witness (DiffuseSpin.output H p t) q →
      c * Real.log (N*p^2) ≤ q * (N*p^4) := by
  obtain ⟨L₀,hu⟩ := universal hc hc'
  refine ⟨L₀,?_⟩
  intro n A r h hz hp hb hn hl s q hw
  exact hu (propagator_unitary h s) (propagator_commutes hz s)
    hp hb hn hl hw

end Squeezing.ChargeLimit
