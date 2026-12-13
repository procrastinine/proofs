module

public import Squeezing.RadiusScale

@[expose] public section

/-!
# Observation times controlled only by the number of spins in one averaging volume
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


open Filter
open scoped Topology

/-- A convenient integral root for choosing an enlargement scale. -/
def root (D b : ℕ) := Nat.findGreatest (fun m => m^(D+4) ≤ b) b

theorem root_le {b m : ℕ} (hm : m^(D+4) ≤ b) : m ≤ root D b :=
  Nat.le_findGreatest ((Nat.le_self_pow (by omega : D+4 ≠ 0) _).trans hm) hm

theorem root_pos {b : ℕ} (hb : 0 < b) : 0 < root D b :=
  Nat.zero_lt_one.trans_le (root_le (by rw [one_pow]; exact hb))

theorem root_pow (D b : ℕ) : (root D b)^(D+4) ≤ b :=
  Nat.findGreatest_spec (P:=fun m => m^(D+4) ≤ b) (Nat.zero_le b) (by simp : 0^(D+4) ≤ b)

theorem root_top (D : ℕ) : Tendsto (root D) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_ge_atTop (m^(D+4))] with b hb
  exact root_le hb

theorem root_upper {b : ℕ} (hb : 0 < b) (hk : root D b ≤ k) :
    b ≤ (2*k)^(D+4) := by
  have hp := (root_pos (D:=D) hb).trans_le hk
  by_contra! he
  have h1 := (root_le he.le).trans hk
  omega

theorem root_small {b : ℕ} (D : ℕ) (hb : 0 < b) :
    (root D b:ℝ)^(D+3)/b ≤ 1/(root D b:ℝ) := by
  have hp := root_pos (D:=D) hb
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_succ]
  exact_mod_cast root_pow D b

def depth (D b : ℕ) (K t : ℝ) := max (root D b) ⌈128*K*t⌉₊

theorem depth_time (D b : ℕ) (hK : 1 ≤ K) (t : ℝ) : t ≤ cutoff K (depth D b K t) := by
  have hk := zero_lt_one.trans_le hK
  rw [cutoff,le_div_iff₀ (by positivity),mul_comm]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem depth_small {b : ℕ} (D : ℕ) (hb : 0 < b) (hK : 1 ≤ K) {t : ℝ} (ht : 1 ≤ t) :
    (depth D b K t:ℝ)^(D+3)/b ≤
      1/(root D b:ℝ) + (129*K)^(D+3)*(t^(D+3)/b) := by
  have hk := zero_lt_one.trans_le hK
  have ht' := zero_lt_one.trans_le ht
  rcases le_total ⌈128*K*t⌉₊ (root D b) with h|h
  · rw [depth,max_eq_left h]
    exact (root_small D hb).trans (le_add_of_nonneg_right (by positivity))
  rw [depth,max_eq_right h]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [←mul_div_assoc,←mul_pow]
  have hx : (⌈128*K*t⌉₊:ℝ) ≤ 129*K*t := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 128*K*t by positivity),
      one_le_mul_of_one_le_of_one_le hK ht]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx _) (by positivity)

variable {b t : ℕ → ℕ} {τ : ℕ → ℝ}

theorem depth_top (D : ℕ) (hb : Tendsto b atTop atTop) (K : ℝ) (τ : ℕ → ℝ) :
    Tendsto (fun i => depth D (b i) K (τ i)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left _ _) ((root_top D).comp hb)

theorem depth_window (hb : Tendsto b atTop atTop) (hK : 1 ≤ K)
    (ht : Tendsto τ atTop atTop)
    (hw : Tendsto (fun i => τ i ^ (D+3) / b i) atTop (𝓝 0)) :
    Tendsto (fun i => (depth D (b i) K (τ i):ℝ)^(D+3)/b i) atTop (𝓝 0) := by
  have hr : Tendsto (fun i => (root D (b i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((root_top D).comp hb)
  have he := (hr.const_div_atTop 1).add (hw.const_mul ((129*K)^(D+3)))
  rw [mul_zero,add_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ he
  filter_upwards [hb.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop 1)]
    with i hi hi'
  exact depth_small D hi hK hi'

theorem depth_tail (D : ℕ) (hb : Tendsto b atTop atTop) (K : ℝ) (τ : ℕ → ℝ) :
    Tendsto (fun i => ((depth D (b i) K (τ i):ℝ)^(D+1) * b i) *
      (2/3:ℝ)^depth D (b i) K (τ i)) atTop (𝓝 0) := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one ((D+1)+(D+4))
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).comp (depth_top D hb K τ)
  have he := hh.const_mul ((2:ℝ)^(D+4))
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ he
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  let n := depth D (b i) K (τ i)
  have hx : (b i:ℝ) ≤ (2*(n:ℝ))^(D+4) := by
    exact_mod_cast root_upper hi (show root D (b i) ≤ n from le_max_left _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (n:ℝ)^(D+1))) (by positivity : 0 ≤ (2/3:ℝ)^n)).trans_eq ?_
  change _ = 2^(D+4)*((n:ℝ)^((D+1)+(D+4))*(2/3:ℝ)^n)
  rw [pow_add,mul_pow]
  ring

end Cells
end Squeezing.Radius
