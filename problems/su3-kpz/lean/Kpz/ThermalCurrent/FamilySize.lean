import Kpz.ThermalCurrent.FastSweep
import Kpz.ThermalCurrent.TrainBound
import Kpz.ThermalCurrent.SpinInput

/-!
# Uniform scales in a two-eigenvalue family

Quadratic growth gives simultaneous bounds on the normalization of
the gate, the variance of the register spin and its operator norm.
All constants are independent of the auxiliary size and the rapidity.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology

theorem quadratic_control {W : ℕ → ℝ} {a K : ℝ} (ha : 0 < a)
    (hw : ∀ s, 1 ≤ s → |W s - a * (s:ℝ)^2| ≤ K * s) :
    ∀ᶠ s : ℕ in atTop, a/2*(s:ℝ)^2 ≤ W s ∧ W s ≤ (2*a)*(s:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*K/a))] with s hs ht
  have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp ht) (Nat.cast_nonneg s)
  obtain ⟨hl₁,hu₁⟩ := abs_le.mp (hw s hs)
  constructor <;> nlinarith only [hl,hl₁,hu₁,show 0 ≤ a*(s:ℝ)^2 by positivity]


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)


/-- Joint quadratic comparison for the two normalizations. -/
structure FamilySize where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  top : 1 ≤ hi
  good : ∀ᶠ s : ℕ in atTop,
    lo*(s:ℝ)^2 ≤ F.W s ∧ F.W s ≤ hi*(s:ℝ)^2 ∧
    lo*(s:ℝ)^2 ≤ (F.aux s).cT ∧ (F.aux s).cT ≤ hi*(s:ℝ)^2

theorem family_size (h₈ : F.R8) : Nonempty (FamilySize F) := by
  obtain ⟨σ,Γ,K,hσ,hΓ,hg⟩ := h₈
  have ht := S.cV_pos
  have hw := quadratic_control (W := F.W) (a := σ^2) (K := K) (by positivity)
    fun s hs => (hg s hs).1
  have hc := quadratic_control (W := F.γ) (K := K) hΓ fun s hs => (hg s hs).2
  refine ⟨⟨min (σ^2/2) (Γ/2*S.V.cT), max 1 (max (2*σ^2) (2*Γ*S.V.cT)),
    by positivity, le_max_left .., ?_⟩⟩
  filter_upwards [hw,hc] with s h₁ h₂
  have hh := sq_nonneg (s:ℝ)
  rw [LaxData.γ, le_div_iff₀ ht, div_le_iff₀ ht,
    mul_right_comm (Γ/2),mul_right_comm (2*Γ)] at h₂
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) hh).trans h₁.1,
    h₁.2.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hh),
    (mul_le_mul_of_nonneg_right (min_le_right ..) hh).trans h₂.1,
    h₂.2.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hh)⟩

variable {F}

namespace FamilySize

variable (H : FamilySize F)

/-- All estimates used below hold simultaneously from some size on. -/
structure Good (s : ℕ) : Prop where
  start : 1 ≤ s
  valid : F.κ ≤ F.W s
  wl : H.lo*(s:ℝ)^2 ≤ F.W s
  wu : F.W s ≤ H.hi*(s:ℝ)^2
  vl : H.lo*(s:ℝ)^2 ≤ (F.aux s).cT
  vu : (F.aux s).cT ≤ H.hi*(s:ℝ)^2

theorem eventually_good : ∀ᶠ s in atTop, H.Good s := by
  filter_upwards [H.good, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F.κ/H.lo))]
    with s h hs hk
  have he : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  exact ⟨hs, ((div_le_iff₀ H.pos).mp hk).trans ((mul_comm _ _).le.trans
    ((mul_le_mul_of_nonneg_left (le_self_pow₀ he (by decide : 2 ≠ 0)) H.pos.le).trans h.1)),
    h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem hi_pos : 0 < H.hi := zero_lt_one.trans_le H.top

variable {H}

theorem Good.size (h : H.Good s) : 0 < (s:ℝ) := by exact_mod_cast h.start

theorem Good.variance (h : H.Good s) : 0 < (F.aux s).cT :=
  (mul_pos H.pos (sq_pos_of_pos h.size)).trans_le h.vl

theorem Good.sqrt (h : H.Good s) :
    Real.sqrt ((N:ℝ) * (F.aux s).cT) ≤ Real.sqrt ((N:ℝ) * H.hi) * s := by
  have he := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.vu (Nat.cast_nonneg N : 0 ≤ (N:ℝ)))
  rwa [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at he

def spinCost (H : FamilySize F) (v : Fin N → ℝ) :=
  (∑ b, |v b|) * Real.sqrt ((N:ℝ) * H.hi)

theorem spinCost_nonneg (v : Fin N → ℝ) : 0 ≤ H.spinCost v := by
  unfold spinCost
  positivity

theorem Good.spin [Nonempty (ι s)] (h : H.Good s) (v : Fin N → ℝ) :
    ‖(F.aux s).act v‖ ≤ H.spinCost v * s := by
  rw [spinCost,mul_assoc,Finset.sum_mul]
  refine norm_sum_le_of_le _ fun b _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((generator_bound _ _).trans h.sqrt) (abs_nonneg _)

end FamilySize
end Kpz.ThermalCurrent
