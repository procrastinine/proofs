module

public import Squeezing.RadiusTail

@[expose] public section

/-!
# Volume-independent constants for a finite observation time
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


open Transfer

def cutoff (K : ℝ) (k : ℕ) := (k:ℝ)/(128*K)

def weight (D R s : ℕ) := (slots D R s:ℝ)⁻¹

def bulk (D R s k : ℕ) (K : ℝ) :=
  64*K^2*growth K*16^D * ((k:ℝ)^(D+2) * weight D R s)

def leakage (D R s k : ℕ) (K : ℝ) :=
  4*K * ((k:ℝ)^D * slots D R s * (2/3:ℝ)^k)

def bound (D R s k : ℕ) (K : ℝ) :=
  2*(48^D*(16^D*bulk D R s k K + leakage D R s k K) + (32^D*cost D)*leakage D R s k K)

def error (D R s k : ℕ) (K : ℝ) := 2*k*bound D R s k K

theorem slots_pos (D : ℕ) (hr : 0 < R) (hs : 0 < s) : 0 < slots D R s := by
  rw [slots]
  positivity

theorem slots_mul (D k R s : ℕ) : slots D (k*R) s = k^D * slots D R s := by
  simp only [slots,mul_pow,mul_assoc]

theorem tile_slots (D k R s : ℕ) :
    slots D (tileSide (k*R)) s = 16^D * slots D (k*R) s := slots_mul _ _ _ _

theorem weight_nn (D R s : ℕ) : 0 ≤ weight D R s := by
  unfold weight
  positivity

theorem bulk_nn (D R s k : ℕ) (hb : Mixer B Δ K) : 0 ≤ bulk D R s k K := by
  have := growth_lo hb
  have := weight_nn D R s
  unfold bulk
  positivity

theorem leakage_nn (D R s k : ℕ) (hK : 0 < K) : 0 ≤ leakage D R s k K := by
  unfold leakage
  positivity

theorem bulk_le (D R s k : ℕ) (hb : Mixer B Δ K) :
    bulk D R s k K ≤ bound D R s k K := by
  have hb' := bulk_nn D R s k hb
  have hl := leakage_nn D R s k hb.positive
  have hc := cost_nn D
  rw [bound]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 48)))
  exact (le_mul_of_one_le_left hb' (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))).trans
    (le_add_of_nonneg_right hl)

theorem bound_nn (D R s k : ℕ) (hb : Mixer B Δ K) : 0 ≤ bound D R s k K :=
  (bulk_nn D R s k hb).trans (bulk_le D R s k hb)

variable {t : ℝ}

theorem time_le (hK : 1 ≤ K) (ht : t ≤ cutoff K k) : t ≤ k := by
  exact ht.trans (div_le_self (by positivity) (by linarith only [hK]))

theorem envelope_bound (hK : 0 < K) (ht : t ≤ cutoff K k) :
    envelope (16*K) k t ≤ (2/3:ℝ)^k := by
  have he : 2*(16*K)*t ≤ k*(1/4:ℝ) := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 128*K)).mp ht]
  have hx : Real.exp (1/4) ≤ 4/3 := by
    have h := Real.add_one_le_exp (-(1/4))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith only [h]
  refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)).trans ?_
  rw [Real.exp_nat_mul,←div_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hx]) _

theorem leakage_le (D R s : ℕ) (hK : 0 < K) (ht : t ≤ cutoff K k) :
    slots D (k*R) s * (4*K*envelope (16*K) k t) ≤ leakage D R s k K := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (envelope_bound hK ht) (by positivity : 0 ≤ 4*K)) (Nat.cast_nonneg (slots D (k*R) s))).trans_eq ?_
  rw [slots_mul,leakage]
  push_cast
  ring

theorem tail_le (D R s : ℕ) (hK : 0 < K) (ht : t ≤ cutoff K k) :
    tailBound D R s k K t ≤ (32^D*cost D)*leakage D R s k K := by
  have := cost_nn D
  exact le_trans (le_of_eq (by rw [tailBound]; ring)) (mul_le_mul_of_nonneg_left
    (leakage_le D R s hK ht) (by positivity))

theorem occupancy (h : N ≤ slots D (tileSide (k*R)) s)
    (hR : 0 < R) (hs : 0 < s) :
    (N:ℝ)*weight D R s ≤ 16^D * (k:ℝ)^D := by
  have hp := slots_pos D hR hs
  rw [weight,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [tile_slots,slots_mul,←mul_assoc] at h
  exact_mod_cast h

theorem time_sq (hK : 1 ≤ K) (hk : 0 < k) (ht : t ≤ cutoff K k) (ht' : 0 ≤ t) :
    (1+|t|)^2 ≤ 4*(k:ℝ)^2 := by
  have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_of_nonneg ht']
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1+t)
    (show 1+t ≤ 2*k by linarith only [time_le hK ht,hx]) 2).trans_eq (by ring)

theorem budget_bulk {B' : Mat n} (hb : Mixer B' Δ K) (h : N ≤ slots D (tileSide (k*R)) s)
    (hR : 0 < R) (hs : 0 < s) (hk : 0 < k) (ht : t ≤ cutoff K k) (ht' : 0 ≤ t) :
    16*K^2 * Real.sqrt N * weight D R s * budget K (N*weight D R s) t ≤
      Real.sqrt N * bulk D R s k K := by
  have hg := zero_le_one.trans (growth_lo hb)
  have hd := weight_nn D R s
  have hx := mul_le_mul (mul_le_mul_of_nonneg_left (occupancy h hR hs) hg)
    (time_sq hb.one hk ht ht') (sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 16*K^2*Real.sqrt N*weight D R s)).trans_eq ?_
  rw [bulk,pow_add]
  ring

theorem contrast_bulk (D R s : ℕ) (hb : Mixer B Δ K)
    (hk : 0 < k) (ht : t ≤ cutoff K k) (ht' : 0 ≤ t) :
    2 * growth K * weight D R s * (1+|t|)^2 ≤ bulk D R s k K := by
  have hg := zero_le_one.trans (growth_lo hb)
  have hd := weight_nn D R s
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ K^2 * 16^D * (k:ℝ)^D :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb.one)
      (one_le_pow₀ (by norm_num))) (one_le_pow₀ hk')
  refine (mul_le_mul_of_nonneg_left (time_sq hb.one hk ht ht')
    (by positivity : 0 ≤ 2 * growth K * weight D R s)).trans ?_
  rw [bulk,pow_add]
  linarith only [mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ growth K * weight D R s * (k:ℝ)^2),
      show 0 ≤ growth K * weight D R s * (k:ℝ)^2 by positivity]

end Cells
end Squeezing.Radius
