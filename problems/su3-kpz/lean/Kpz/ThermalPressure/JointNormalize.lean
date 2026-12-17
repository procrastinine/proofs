import Kpz.ThermalPressure.JointRows

/-!
# Changing the normalization of the conserved probe
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

open Kpz.ThermalState.Fusion
variable {d : ℕ}

def kernel_mul {f g : ℝ → ℝ → ℂ} (K : StripKernel f) (c : ℂ)
    (h : ∀ u v, c * f u v = g u v) : StripKernel g where
  K z w := c * K.K z w
  real u v := by rw [K.real,h]
  left z hz := differentiableOn_const _ |>.mul (K.left _ hz)
  right z hz := differentiableOn_const _ |>.mul (K.right _ hz)
  continuous := continuousOn_const.mul K.continuous

namespace RowFamily

variable (F : RowFamily E e d)

def scale (a : ℂ) : RowFamily E (a • e) d where
  R := F.R
  b i u := a • F.b i u
  unit := F.unit
  rows := F.rows
  spatial := F.spatial
  time := F.time
  gradient i u := by rw [map_smul,map_smul,← smul_sub,← smul_sub,F.gradient]
  K i := kernel_mul (F.K i) (conj a * a)
    (fun u v => by rw [inner_smul_left,inner_smul_right]; ring)
  bound := by
    obtain ⟨C,hc,p,hb⟩ := F.bound
    refine ⟨‖conj a * a‖ * C,by positivity,p,fun i z hz => ?_⟩
    change ‖(conj a * a) * (F.K i).K (conj z) z‖ ≤ _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ _ hz) (norm_nonneg _)

variable {F}

theorem Paired.scale {Y : RowIndex d → ℂ → H} (h : F.Paired Y) (a : ℂ) :
    (F.scale a).Paired (fun i z => a • Y i z) := by
  obtain ⟨S,hs,h₀,hk⟩ := h
  refine ⟨insert (a • e) S, hs.mono (subset_insert _ _),mem_insert _ _,?_⟩
  intro i x hx
  rcases hx with (rfl | hx)
  · obtain ⟨⟨K⟩,h⟩ := hk i e h₀
    refine ⟨⟨kernel_mul K (conj a * a) (fun u v => ?_)⟩,fun z hz => ?_⟩
    · rw [map_smul,map_smul,inner_smul_left,inner_smul_right,mul_assoc]
      rfl
    obtain ⟨L,hL⟩ := h z hz
    have hm (u v : ℝ) : (conj a * a) * ⟪e,F.R i v (F.R i u e)⟫_ℂ =
        ⟪a • e, F.R i v (F.R i u (a • e))⟫_ℂ := by
      rw [map_smul,map_smul,inner_smul_left,inner_smul_right]; ring
    refine ⟨kernel_mul L _ hm,?_⟩
    change (conj a * a) * L.K _ _ = _
    rw [hL,inner_smul_left,inner_smul_right]; ring
  · obtain ⟨K,h⟩ := hk i x hx
    refine ⟨K,fun z hz => ?_⟩
    obtain ⟨L,hL⟩ := h z hz
    have hm (u v : ℝ) : a * ⟪x,F.R i v (F.R i u e)⟫_ℂ =
        ⟪x,F.R i v (F.R i u (a • e))⟫_ℂ := by
      rw [map_smul,map_smul,inner_smul_right]
    refine ⟨kernel_mul L _ hm,?_⟩
    change a * L.K _ _ = _
    rw [hL,inner_smul_right]

end RowFamily

end Joint

end Kpz.ThermalPressure
