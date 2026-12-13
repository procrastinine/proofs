module

public import Squeezing.WeakAxisLaw

@[expose] public section

/-!
# A power-law gain in a periodic nearest-neighbor magnet
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

open Filter DiffuseSpin MixedNoise
open scoped Topology

namespace Power

/-- k is the 120th root of the number of spins. The anisotropy is
N^(-11/6), and the slow time at readout is N^(1/10). -/
def k (i : ℕ) := i+2
def size (i : ℕ) := k i ^ 120
def coupling (i : ℕ) := 1/(k i : ℝ)^220
def time (i : ℕ) := (k i : ℝ)^232
def intervalLength (i : ℕ) := k i ^ 108
def traceLength (i : ℕ) := k i ^ 74
def shift (i : ℕ) := (k i : ℝ)^12
def cutoff (i : ℕ) := 1/(k i : ℝ)^148

theorem start (i : ℕ) : 1 < k i := by unfold k; omega

theorem lower (i : ℕ) : (2:ℝ) ≤ k i := by exact_mod_cast (show 2 ≤ k i from start i)

instance (i : ℕ) : NeZero (size i) := ⟨by unfold size k; positivity⟩

theorem slow (i : ℕ) : coupling i*time i = (k i:ℝ)^12 := by
  have hk := lower i
  have hp : 0 < (k i:ℝ) := by linarith
  unfold coupling time
  field_simp

theorem fits (i : ℕ) :
    Window (size i) (intervalLength i) (traceLength i) (coupling i) (shift i) (cutoff i) := by
  have hk := lower i
  have hp : 0 < (k i:ℝ) := by linarith only [hk]
  have h1 : 1 ≤ (k i:ℝ) := by linarith only [hk]
  have h0 := start i
  have h0' := zero_lt_one.trans h0
  unfold size intervalLength traceLength coupling shift cutoff
  refine ⟨⟨by positivity, pow_lt_pow_right₀ h0 (by decide),?_,by positivity,?_⟩,
    by positivity, pow_lt_pow_right₀ h0 (by decide),?_,?_,?_,?_⟩
  · push_cast
    exact le_of_eq (by field_simp)
  · push_cast
    have h2 : 8 ≤ (k i:ℝ)^4 :=
      le_trans (by norm_num : (8:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hk 4)
    have h3 := one_le_pow₀ h1 (n:=108)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (k i:ℝ)^108 by positivity),h3]
  · push_cast
    rw [←pow_mul]
  · field_simp
    exact one_le_pow₀ h1
  · field_simp
    exact hk.trans (le_self_pow₀ h1 (by decide))
  · push_cast
    exact (pow_le_pow_right₀ h1 (show 12+74 ≤ 120 by decide)).trans'
      (by rw [pow_add])

theorem error (i : ℕ) :
    accuracy (size i) (traceLength i) (coupling i) (shift i) (time i) ≤ 2072/(k i:ℝ) := by
  have hk := lower i
  have hp : 0 < (k i:ℝ) := by linarith only [hk]
  have h1 : 1 ≤ (k i:ℝ) := by linarith only [hk]
  have ht : 0 < time i := by unfold time; positivity
  have hs (n : ℕ) : Real.sqrt ((k i:ℝ)^(2*n)) = (k i:ℝ)^n := by
    rw [mul_comm,pow_mul,Real.sqrt_sq (by positivity)]
  have ha : coupling i * (size i:ℝ) * (traceLength i:ℝ) = (1/(k i:ℝ)^13)^2 := by
    unfold coupling size traceLength
    push_cast
    field_simp
  rw [accuracy,abs_of_pos ht,slow,ha,Real.sqrt_sq (by positivity)]
  unfold size traceLength shift
  push_cast
  rw [show Real.sqrt ((k i:ℝ)^120) = (k i:ℝ)^60 from hs 60,
    show Real.sqrt ((k i:ℝ)^74) = (k i:ℝ)^37 from hs 37]
  have hl : (k i:ℝ)^12 / (k i:ℝ)^60 + 1/(k i:ℝ)^37 ≤ 2/(k i:ℝ)^37 := by
    field_simp
    linarith only [one_le_pow₀ h1 (n:=11)]
  have hu : 1+(k i:ℝ)^12 ≤ 2*(k i:ℝ)^12 := by
    linarith only [one_le_pow₀ h1 (n:=12)]
  calc
    _ ≤ 124*(2/(k i:ℝ)^37)*(2*(k i:ℝ)^12)^3 + 44*(1/(k i:ℝ)^13)*(2*(k i:ℝ)^12) := by
      gcongr
    _ = _ := by field_simp; ring

theorem grow_k : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => by
  change i ≤ i+2
  omega) tendsto_id

theorem proof : Run size intervalLength traceLength coupling shift cutoff time := by
  have hr : Tendsto (fun i => (k i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow_k
  refine ⟨(tendsto_pow_atTop (by decide : 120 ≠ 0)).comp grow_k,Eventually.of_forall fits,
    (tendsto_pow_atTop (by decide : 232 ≠ 0)).comp hr,?_,?_⟩
  · simp_rw [slow]
    exact (tendsto_pow_atTop (by decide : 12 ≠ 0)).comp hr
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) (Eventually.of_forall error)
    ((tendsto_const_nhds (x:=(2072:ℝ))).div_atTop hr)
  unfold accuracy shift coupling
  positivity

theorem polarized : polarizedGainWithin proof.family time := proof.polarized

theorem squeezing :
    Vanishing (fun i => GraphCost.quench (generator (size i) (coupling i)) (time i)) ∧
    Tendsto (fun i => (k i:ℝ)^24 * Mixed.cost
      (GraphCost.quench (generator (size i) (coupling i)) (time i))) atTop (𝓝 1) := by
  have he := proof.law
  simp_rw [slow,←pow_mul] at he
  exact he

end Power
end Squeezing.WeakAxis
