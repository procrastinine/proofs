module

public import Squeezing.TiltedSpinRadial

@[expose] public section

/-!
# A moment bound for all transverse and longitudinal words

The pressure maximum gives an exponential moment of the radial
eigenvalue. Combining it with the word estimate yields uniform bounds
at the square-root scale, even in the presence of arbitrary rotationally
invariant exchange.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry Velocity GraphCost TowerIdentity
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

open QuarticThermal.Distance (law_pos)

def factor (u m : ℝ) (k : ℕ) :=
  (2/u)^k * k.factorial * Real.exp (u*m*k)

def wordBound (u m A : ℝ) (k : ℕ) :=
  Real.sqrt (factor u m k * (Real.exp A * midpointCost u m))

theorem factor_pos {u : ℝ} (hu : 0 < u) (m : ℝ) (k : ℕ) : 0 < factor u m k := by
  unfold factor
  have hk := Nat.factorial_pos k
  positivity

theorem radial_power {u f : ℝ} (hn : 0 < N) (hu : 0 < u) (hm : 0 ≤ m) (hf : 0 ≤ f) (k : ℕ) :
    (f+2*N*m*k)^k ≤ (N^k * factor u m k) * Real.exp (u*f/N/2) := by
  have hN : 0 < (N:ℝ) := by positivity
  let z := u*f/N/2+u*m*k
  have hz : 0 ≤ z := by unfold z; positivity
  have he : f+2*N*m*k = (N*(2/u))*z := by unfold z; field_simp
  have hh := Real.pow_div_factorial_le_exp z hz k
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [he,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp hh) (by positivity)).trans_eq ?_
  unfold z
  rw [factor,Real.exp_add]
  ring

structure Localized (σ : Op N) (m : ℝ) (B : ℕ → ℝ) : Prop extends Density σ where
  radius : 0 < m
  moment : ∀ ⦃k T⦄, Word m k T → rms σ T ≤ B k * (Real.sqrt N)^k

theorem localized (hn : 0 < N) (hk : Rotational K) (h : Peak K β J m A) :
    Localized (initial K β J m) m (wordBound (β*J/2) m A) := by
  refine ⟨initial_density hk _ _ _,h.radius,fun k T ht => ?_⟩
  let u := β*J/2
  let s := levels hk
  have hu : 0 < u := h.scale
  have hp := factor_pos hu m k
  have hc := midpointCost_pos hu h.radius
  apply le_of_sq_le_sq _ (by unfold wordBound; positivity)
  rw [(frame s hk β J m).rms_eq]
  change ∑ i, prob s β J m i * ‖T (basis s i)‖^2 ≤ (wordBound u m A k * (Real.sqrt N)^k)^2
  have hh (i) : ‖T (basis s i)‖^2 ≤ ((N:ℝ)^k * factor u m k) * Real.exp (u*radial s m i/N/2) := by
    have hr := (radial_nonneg s m i).2
    exact (ht.radial h.radius.le ((basis s).norm_eq_one i) hr (radial_level s m i)).trans
      (radial_power hn hu h.radius.le hr k)
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i)
    (show 0 ≤ prob s β J m i from (law_pos _ _ _).le)) ?_
  simp_rw [mul_left_comm (prob s β J m _) ((N:ℝ)^k * factor u m k),←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (radial_exp s hn h) (by positivity)).trans_eq ?_
  rw [wordBound,mul_pow,Real.sq_sqrt (by positivity),←pow_mul,mul_comm k 2,pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold u
  ring

theorem Localized.expect {B : ℕ → ℝ} (h : Localized σ m B) (ht : Word m k T) :
    |mean σ T| ≤ B k * (Real.sqrt N)^k :=
  (Ward.prepared_mean h.positive h.trace).trans (h.moment ht)

end Squeezing.TiltedSpin
