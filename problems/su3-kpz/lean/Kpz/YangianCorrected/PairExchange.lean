import Kpz.YangianCorrected.PairActions

/-!
# Formal Yang–Baxter for fused lines and an arbitrary corrected interval

The ordinary rational exchange intertwines the two fused products. The
physical spin need only have a compact involution on the two Yangian levels.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


lemma extends_last {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : Mat ι →ₐ[ℂ] Mat κ) {Y : Mat α} {P : PowerSeries (PairM ι α)}
    (h : Commute (C (siteHom ι α Y)) P) :
    Commute (C (siteHom κ α Y)) (PowerSeries.map (extend α f).toRingHom P) := by
  have he := h.map (PowerSeries.map (extend α f).toRingHom)
  rw [PowerSeries.map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,extend_siteHom] at he
  exact he

lemma last_survives {D : PairM (SymIdx 2 s × SymIdx 2 t) α}
    (hm : Solution q j M) (ht : 0 < t)
    (hc : Braid.Central (oneSpin α s t) (twoSpin α s t) (site s t q) (site s t j) D) :
    Commute (C D) (lifted α s t) ∧ Commute (C D) (indirect M s t) := by
  have he := physical_only (s:=s) (t:=t) (X:=D) hc.1 hc.2.1
  have hp (X : Triple (Mat α)) (h : ∀ a, Commute D (site s t X a)) (a : Axis) :
      Commute (trL D) (X a) := by
    have hu := (h a).eq
    rw [he,site,Function.comp_apply,← map_mul,← map_mul] at hu
    exact kron_left_injective (ι:=SymIdx 2 s × SymIdx 2 t) hu
  rw [he]
  exact ⟨lifted_passive (fun _ => trL D) s t Axis.h,
    extends_last (siteHom (SymIdx 2 s) (SymIdx 2 t))
      (formal_passive hm ht (hp _ hc.2.2.1) (hp _ hc.2.2.2))⟩

theorem formal_braid (hm : Solution q j M) (hc : Compact q j) (hs : t < s) (ht : 0 < t) :
    lifted α s t * direct M s t * indirect M s t =
      indirect M s t * direct M s t * lifted α s t :=
  (exchanges hm hs ht).braid (rates j hs ht) (compact_site hc s t)
    (fun _ h => last_survives hm ht h)

open Jet

def panel (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) :=
  firstTwo (SymIdx 2 s) (SymIdx 2 t) α ∘ sector s t

lemma panel_series (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) (v : ℂ) :
    PowerSeries.map (firstTwo (SymIdx 2 s) (SymIdx 2 t) α).toRingHom
      (exchangeSeries (sector s t) ((s:ℝ)-t) v) =
    exchangeSeries (panel α s t) ((s:ℝ)-t) v := by
  rw [exchangeSeries,exchangeSeries,map_sum]
  refine sum_congr rfl fun i _ => ?_
  apply PowerSeries.ext
  intro n
  rw [coeff_map,times,times,coeff_mk,coeff_mk,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,map_smul]
  rfl

lemma lifted_inverse (α : Type) [Fintype α] [DecidableEq α] (hs : t < s) :
    lifted α s t * exchangeSeries (panel α s t) ((s:ℝ)-t) (-1) = 1 := by
  rw [lifted,← panel_series,← map_mul,(sector_resolution hs.le).inverse
    (sub_pos.mpr (by exact_mod_cast hs)),map_one]

theorem formal_interchange (hm : Solution q j M) (hc : Compact q j) (hs : t < s) (ht : 0 < t) :
    exchangeSeries (panel α s t) ((s:ℝ)-t) 1 * (direct M s t * indirect M s t) *
      exchangeSeries (panel α s t) ((s:ℝ)-t) (-1) = indirect M s t * direct M s t := by
  rw [← panel_series,← lifted,← mul_assoc,formal_braid hm hc hs ht,
    mul_assoc (_*_ : PowerSeries _) (lifted α s t),lifted_inverse α hs,mul_one]

end Kpz.Yangian.Corrected.Symmetric.Pair

