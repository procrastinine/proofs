import Kpz.ThermalPressure.RationalCrossing
import Kpz.ThermalPressure.TimeTransport

/-!
# Small exchange and the exceptional temperature

Take any nonzero interaction with vanishing exchange coefficient.
Adding a small positive exchange produces a unique positive zero.
Its initial slope is determined by the trace of the square of a
local observable at one end of the row.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


open Set
namespace Kpz.ThermalPressure
open Kpz.ThermalDefect.Slots


variable (Q : RationalSquare V) (site : RowIndex k) (b : ℂ)

def WeakCrossing (e c : Coeff m) (slope : ℝ) : Prop :=
  ∃ β : ℝ → ℝ,
    (∀ᶠ s : ℝ in 𝓝[>] 0, 0 < β s ∧
      deriv (timeFactor site Q b (s • e + c)) (β s) < 0 ∧
      ∀ t, timeFactor site Q b (s • e + c) t = 0 ↔ t = β s) ∧
    Tendsto (fun s : ℝ => β s / s) (𝓝[>] 0) (𝓝 slope)

variable {Q site b}
    (v : Fin N → ℝ) (hv : V.act v ≠ 0)
    (hnorm : ∑ i, (v i)^2 = (k:ℝ)) (hb : b * N = k)
    (ha : G.Cadj = 2 * k) (hρ : (Fusion.ratio k (site.1.val+1) (site.2+1)).re = k * V.cT)

include hv hnorm hb ha hρ

theorem weak_exchange (e c : Coeff m) (he : e.val 0 = 1) (hc : c.val 0 = 0)
    (hn : c ≠ 0) :
    0 < endVariance Q v c 0 ∧
    WeakCrossing Q site b e c (k * (Fusion.ratio k (site.1.val+1) (site.2+1)).re / endVariance Q v c 0) := by
  have hc' : c.val ≠ 0 := fun h => hn (Subtype.ext h)
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from by have := site.1.isLt; omega)
  have hi : Q.susceptibility v 0 = (Fusion.ratio k (site.1.val+1) (site.2+1)).re := by
    rw [Q.susceptibility_zero,ms,V.act_herm,Kpz.LaxChain.ntr_act_mul_act,hnorm,hρ,
      Complex.ofReal_re,mul_comm]
  obtain ⟨β,hβ,hl⟩ := rational_crossing Q v hv e.val c he hc hc'
  refine ⟨variance_positive Q v c hv hc' 0,β,?_,?_⟩
  · filter_upwards [hβ,self_mem_nhdsWithin] with s hs hp
    have hs' : 0 < s := hp
    let y := s • e + c
    have hy : y.val ≠ 0 := by
      have he' : y.val 0 = s := by
        change (s • e.val + c.val) 0 = s
        simp [he,hc]
      intro h
      rw [h] at he'
      exact hs'.ne he'
    refine ⟨hs.1,?_,?_⟩
    · have S := Q.statics v hv
      rw [funext (time_overlap Q v site hv hb ha hρ y),deriv_div_const,hnorm,div_self hk.ne']
      exact div_neg_of_neg_of_pos (S.potential.overlap_deriv_neg S.casimir hy _) (by norm_num)
    · intro t
      rw [← time_zeros Q v site hv hb ha hρ]
      change t ∈ Q.thermalZeros (s • e.val + c.val) ↔ _
      rw [hs.2,mem_singleton_iff]
  · rwa [ha,hi,mul_assoc (2:ℝ),mul_div_mul_left _ _ two_ne_zero] at hl

/-- The energy current can be represented in every cell of length at least four.
The coefficient in the limit needs only a two-site trace. -/
theorem energy_current_crossing (hm : 4 ≤ m) :
    0 < currentVariance Q.h8 (V.act v) ∧
    WeakCrossing Q site b (basisCharge m 0 (by omega)) (basisCharge m 1 hm)
      (k * (Fusion.ratio k (site.1.val+1) (site.2+1)).re / currentVariance Q.h8 (V.act v)) := by
  let e := basisCharge m 0 (by omega)
  let c := basisCharge m 1 hm
  have he : e.val 0 = 1 := by simp [e,basisCharge,ThermalHierarchy.axis]
  have hc : c.val 0 = 0 := by simp [c,basisCharge,ThermalHierarchy.axis]
  have hn : c ≠ 0 := by
    intro hz
    have hr : c.val 1 = 1 := by simp [c,basisCharge,ThermalHierarchy.axis]
    rw [hz] at hr
    exact zero_ne_one hr
  have hi := weak_exchange (Q:=Q) (site:=site) v hv hnorm hb ha hρ e c he hc hn
  have hv₀ : endVariance Q v c 0 = currentVariance Q.h8 (V.act v) := by
    rw [two_charge_variance Q v c 0 (by simp [c,basisCharge])]
    simp
  rw [hv₀] at hi
  exact hi

end Kpz.ThermalPressure
