module

public import Squeezing.DiffuseDetector

@[expose] public section

/-!
# A two-sided finite-volume comparison for every detector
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
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

structure Estimate (ρ : Op N) (p s e : ℝ) : Prop where
  centered : Centered ρ
  contrast : |magnetization ρ - p| ≤ e
  noise : ∀ u v, |detector ρ u v - Real.sqrt (quadratic s u v)| ≤ e * |u|

theorem estimate (hn : 2 ≤ N) (hk : Rotational K) (hb : Bonds T L)
    (a : Expansion K k J R) (hp : 0 ≤ p) (hu : p ≤ 1) (d t : ℝ) :
    Estimate (output (system K T) p t) p (shear p d t) (error k J L T d t) := by
  have he := system_symmetric hk T
  have hc := system_charge hk T
  refine ⟨output_centered hn he hc (system_reflection hk _) hp hu t,
    polarization (by omega) hk hb a hp hu d t,fun u v => ?_⟩
  have hh := detector_change he hc hp hu d t u v
  rw [detector_initial hn hp hu] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (spin_error hk hb a hp hu d t) (by norm_num)) (Real.sqrt_nonneg _)

namespace Estimate
variable {ρ : Op N} {s e : ℝ} (h : Estimate ρ p s e)
include h

theorem nonneg : 0 ≤ e := (abs_nonneg _).trans h.contrast

theorem ray (u v : ℝ) :
    (1-e) * Real.sqrt (quadratic s u v) ≤ detector ρ u v ∧
    detector ρ u v ≤ (1+e) * Real.sqrt (quadratic s u v) := by
  have hu : |u| ≤ Real.sqrt (quadratic s u v) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have ha := abs_le.mp ((h.noise u v).trans (mul_le_mul_of_nonneg_left hu h.nonneg))
  constructor <;> linarith only [ha.1,ha.2]

theorem lower (he : e ≤ 1) {q : ℝ} (hw : Witness ρ q) :
    ((1-e)*root s)^2 / magnetization ρ ^2 ≤ q := by
  obtain ⟨hp,u,v,hn,hc⟩ := (detector_plane h.centered).mp hw
  have hr := root_pos s
  rw [div_le_iff₀ (sq_pos_of_ne_zero hp)]
  refine le_trans (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr he) hr.le) ?_ 2) hc
  refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr he)).trans (h.ray u v).1
  exact (Real.sqrt_sq hr.le).symm.le.trans (Real.sqrt_le_sqrt (shear_lower s hn))

theorem witness (hm : magnetization ρ ≠ 0) :
    Witness ρ (((1+e)*root s)^2 / magnetization ρ ^2) := by
  obtain ⟨u,v,hn,hc⟩ := shear_minimum s
  refine (detector_plane h.centered).mpr ⟨hm,u,v,hn,?_⟩
  rw [div_mul_cancel₀ _ (sq_pos_of_ne_zero hm).ne']
  have hb := (h.ray u v).2
  rw [hc,Real.sqrt_sq (root_pos s).le] at hb
  exact pow_le_pow_left₀ (detector_pos _ _ _) hb 2

theorem sandwich (hm : magnetization ρ ≠ 0) (he : e ≤ 1) :
    ((1-e)*root s)^2 / magnetization ρ ^2 ≤ Mixed.cost ρ ∧
    Mixed.cost ρ ≤ ((1+e)*root s)^2 / magnetization ρ ^2 := by
  have hb : ∀ q ∈ {q | Witness ρ q}, ((1-e)*root s)^2 / magnetization ρ ^2 ≤ q :=
    fun _ hw => h.lower he hw
  exact ⟨le_csInf ⟨_,h.witness hm⟩ hb,csInf_le ⟨_,hb⟩ (h.witness hm)⟩

end Estimate

end Squeezing.DiffuseSpin
