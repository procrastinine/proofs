module

public import Squeezing.IsingReadout
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The sharp asymptotic lower bound for arbitrary Ising graphs

The condition 8 c³ < 9 says that c lies below the one-axis
twisting constant. The threshold on V is independent of the fields,
couplings, observation time and number of particles.
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

open GuardHilbert Protection Conjecture
open Complex (I)

open Filter
open scoped Topology

def unitScale (V : ℝ) := V^((1:ℝ)/6)

theorem sixth {V : ℝ} (hV : 0 ≤ V) : unitScale V ^ 6 = V := by
  rw [unitScale,←Real.rpow_mul_natCast hV]
  norm_num

theorem fourth {V : ℝ} (hV : 0 ≤ V) : unitScale V ^ 4 = V^((2:ℝ)/3) := by
  rw [unitScale,←Real.rpow_mul_natCast hV]
  norm_num

theorem rescaled_limit (s : ℝ) :
    Tendsto (fun V => price V (s / (unitScale V)^2)) atTop (𝓝 (2*Real.sqrt 2/3*s^3)) := by
  have ht : Tendsto (fun V => (unitScale V)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6))
  let f (a : ℝ) := 3*s*a^2+6*s^2*a^4+5*s^2*a+4*s^3*a^3+2*Real.sqrt 2/3*s^3
  have hc : Continuous f := by unfold f; fun_prop
  have he := (hc.tendsto 0).comp ht
  rw [show f 0 = 2*Real.sqrt 2/3*s^3 by simp [f]] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hV
  have ha : 0 < unitScale V := by unfold unitScale; positivity
  have hs : Real.sqrt V = unitScale V ^ 3 := by
    rw [←Real.sqrt_sq (by positivity : 0 ≤ unitScale V^3),←pow_mul]
    norm_num [sixth hV.le]
  change f (unitScale V)⁻¹ = _
  unfold price f
  rw [hs]
  have ht₀ := sixth hV.le
  generalize unitScale V = a at ha ht₀ ⊢
  rw [←ht₀]
  field_simp
  ring

theorem sharp_scalar {c : ℝ} (hc : 0 ≤ c) (hk : 8*c^3 < 9) :
    ∀ᶠ V : ℝ in atTop, ∀ q ≥ 0, 1 ≤ price V (Real.sqrt q) →
      c < V^((2:ℝ)/3)*q := by
  have he : 2*Real.sqrt 2/3*Real.sqrt c^3 < 1 := by
    by_contra! h
    have hb := pow_le_pow_left₀ zero_le_one h 2
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num),←pow_mul,mul_comm 3 2,
      pow_mul,Real.sq_sqrt hc] at hb
    linarith only [hk,hb]
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (rescaled_limit (Real.sqrt c)).eventually (gt_mem_nhds he)] with V hV hb q hq hp
  by_contra! hh
  have hu : 0 < unitScale V := by unfold unitScale; positivity
  have hs : Real.sqrt q ≤ Real.sqrt c / (unitScale V)^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt hq,Real.sq_sqrt hc,←pow_mul]
    simpa only [show 2*2=(4:ℕ) by norm_num,fourth hV.le,mul_comm q] using hh
  exact (not_le.mpr hb) (hp.trans (price_mono hV.le (Real.sqrt_nonneg _) hs))

theorem universal {c : ℝ} (hc : 0 ≤ c) (hk : 8*c^3 < 9) :
    ∀ᶠ V : ℝ in atTop, ∀ N : ℕ, 0 < N → ∀ d : Angles N, d.Reach V →
      ∀ t q : ℝ, squeezeWitness (schrodinger d.H t (plusX N)) q →
        c < V^((2:ℝ)/3)*q := by
  filter_upwards [sharp_scalar hc hk] with V hV N hn d hd t q hw
  obtain ⟨hq,hp⟩ := d.quench_bound hn hd hw
  exact hV q hq hp

theorem all_graphs {c : ℝ} (hc : 0 ≤ c) (hk : 8*c^3 < 9) :
    ∀ᶠ N : ℕ in atTop, ∀ d : Angles N, ∀ t q : ℝ,
      squeezeWitness (schrodinger d.H t (plusX N)) q → c < (N:ℝ)^((2:ℝ)/3)*q := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (universal hc hk)] with N hn hN d
  exact hN N hn d d.reaches

end Squeezing.Ising
