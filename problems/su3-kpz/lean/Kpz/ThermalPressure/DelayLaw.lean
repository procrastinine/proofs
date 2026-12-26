import Kpz.ThermalPressure.Cooling

/-!
# The onset theorem in terms of equilibrium data

For positive exchange the scale separates from the inverse
temperature by concavity alone. Either sign admits a more quantitative
conclusion whenever the susceptibility and its integral give a lower
bound for the scale.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.LaxFamily Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport
open Kpz.ThermalHierarchy Kpz.Yangian Kpz.ThermalDefect.Slots.Rectangular
open Kpz.ThermalTransport.SumRule Matrix
open scoped Topology

namespace Kpz.ThermalPressure.Kernel.Onset

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
    (hS : IsDefiningSU S) {site : RowIndex d}
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
    (hc : Periodic.width (axis 0) + 1 ≤ m) {v : Fin n → ℝ} (hv : v ≠ 0)
    {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}

/-- The two statements about times shorter than the proposed scale.
For the canonical response only positivity of the time is required. -/
def Suppressed (Γ : ℝ → ℝ) (b s : ℝ → ℝ) : Prop :=
  ∀ t : ℝ → ℝ, Tendsto (fun x => t x / s x) atTop (𝓝 0) →
    ((∀ᶠ x : ℝ in atTop, x ≤ t x) →
      Tendsto (fun x => second hS D hc hv (b x) (t x) /
        (amplitude hS D Γ (b x) * t x ^ (4/3:ℝ))) atTop (𝓝 0)) ∧
    ((∀ᶠ x in atTop, 0 < t x) →
      Tendsto (fun x => switched (spectrum hS D hc hv (b x)) |b x| 0 (t x) /
        (amplitude hS D Γ (b x) * t x ^ (4/3:ℝ))) atTop (𝓝 0))

def Law (Γ : ℝ → ℝ) (b s : ℝ → ℝ) : Prop :=
  (∀ θ ∈ Ioo (0:ℝ) 1, (∀ x, (startingTimes (second hS D hc hv (b x))
      (amplitude hS D Γ (b x)) θ).Nonempty) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c*s x ≤ delay (second hS D hc hv (b x))
      (amplitude hS D Γ (b x)) θ) ∧
  Suppressed hS D hc hv Γ b s

variable {b s : ℝ → ℝ}

lemma smaller {t u : ℝ → ℝ} (hs : ∀ᶠ x in atTop, 0 < s x)
    {c : ℝ} (hc : 0 < c) (he : ∀ᶠ x in atTop, c*s x ≤ u x)
    (ht : ∀ᶠ x in atTop, 0 < t x) (hl : Tendsto (fun x => t x / s x) atTop (𝓝 0)) :
    Tendsto (fun x => t x / u x) atTop (𝓝 0) := by
  have hu := hl.div_const c
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hs,he,ht] with x h₁ h₂ h₃
    exact div_nonneg h₃.le ((mul_pos hc h₁).le.trans h₂)
  filter_upwards [hs,he,ht] with x h₁ h₂ h₃
  exact (div_le_div_of_nonneg_left h₃.le (mul_pos hc h₁) h₂).trans_eq (by ring)

lemma suppressed (hΓ : 0 < Γ 0) (hb : ∀ᶠ x in atTop, |b x| = x)
    (hs : ∀ᶠ x in atTop, 0 < s x)
    {c : ℝ} (h₀ : 0 < c) (he : ∀ᶠ x in atTop, c*s x ≤ timescale hS D v Γ (b x)) :
    Suppressed hS D hc hv Γ b s := by
  have hp : ∀ᶠ x in atTop, 0 < |b x| := by
    filter_upwards [hb,eventually_gt_atTop 0] with x hi hx
    rwa [hi]
  intro t hl
  constructor
  · intro ht
    have ht' : ∀ᶠ x in atTop, |b x| ≤ t x := by
      filter_upwards [hb,ht] with x h₁ h₂
      rwa [h₁]
    have ht₀ := (hp.and ht').mono (fun _ h => h.1.trans_le h.2)
    exact SumRule.suppression hp (fun x => amplitude_pos hS D hΓ (b x))
      (fun x => expense_pos hS D hv (b x)) (fun x => bound hS D hc hv (b x))
      (fun x => variance_eq hS D hc hv (b x)) ht' (smaller hs h₀ he ht₀ hl)
  intro ht
  exact static_suppression hp (fun x => amplitude_pos hS D hΓ (b x))
    (fun x => expense_pos hS D hv (b x)) (fun x => bound hS D hc hv (b x)) ht
    (smaller hs h₀ he ht hl)

variable [NeZero (d-1)] (hd : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
  (hq₀ : q ≠ 0) (hqt : trace q = 0)
include hd hΓ hq hq₀ hqt

theorem lower_delay (hb : ∀ᶠ x in atTop, |b x| = x)
    (hl : Tendsto (fun x => |b x| / timescale hS D v Γ (b x)) atTop (𝓝 0))
    {θ c : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c) (he : c < θ^(3/2:ℝ)) :
    ∀ᶠ x in atTop, c*timescale hS D v Γ (b x) ≤
      delay (second hS D hc hv (b x)) (amplitude hS D Γ (b x)) θ := by
  have hp : ∀ᶠ x in atTop, 0 < |b x| := by
    filter_upwards [hb,eventually_gt_atTop 0] with x hi hx
    rwa [hi]
  exact delayed hp (fun x => amplitude_pos hS D (hΓ.zero_pos hd hq hq₀ hqt) (b x))
    (fun x => expense_pos hS D hv (b x)) (fun x => bound hS D hc hv (b x))
    (fun x => variance_eq hS D hc hv (b x))
    (fun x => finite_delay hS D hc hv hd hΓ hq hq₀ hqt (b x) hθ.2) hl hθ.1 hc₀ he

theorem of_estimate (hb : ∀ᶠ x in atTop, |b x| = x) (hs : ∀ᶠ x in atTop, 0 < s x)
    (hl : Tendsto (fun x => x / s x) atTop (𝓝 0))
    {c : ℝ} (h₀ : 0 < c) (he : ∀ᶠ x in atTop, c*s x ≤ timescale hS D v Γ (b x)) :
    Law hS D hc hv Γ b s := by
  refine ⟨fun θ hθ => ⟨fun x => finite_delay hS D hc hv hd hΓ hq hq₀ hqt (b x) hθ.2,?_⟩,
    suppressed hS D hc hv (hΓ.zero_pos hd hq hq₀ hqt) hb hs h₀ he⟩
  have hp := Real.rpow_pos_of_pos hθ.1 (3/2:ℝ)
  have ht : Tendsto (fun x => |b x| / timescale hS D v Γ (b x)) atTop (𝓝 0) := by
    refine (smaller (t := id) hs h₀ he (eventually_gt_atTop 0) hl).congr' ?_
    filter_upwards [hb] with x h
    rw [h,id]
  refine ⟨θ^(3/2:ℝ)/2*c,mul_pos (half_pos hp) h₀,?_⟩
  filter_upwards [he,lower_delay hS D hc hv hd hΓ hq hq₀ hqt hb ht hθ
    (half_pos hp) (half_lt_self hp)] with x hx h
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx (half_pos hp).le).trans h

theorem antiferromagnetic :
    Law hS D hc hv Γ id (timescale hS D v Γ) := by
  have hz := hΓ.zero_pos hd hq hq₀ hqt
  have hb : ∀ᶠ x : ℝ in atTop, |id x| = x :=
    (eventually_gt_atTop 0).mono fun _ h => abs_of_pos h
  have hs := (eventually_gt_atTop 0).mono fun _ h => time_pos hS D hv hz h.ne'
  refine of_estimate hS D hc hv hd hΓ hq hq₀ hqt hb hs ?_ one_pos
    (Eventually.of_forall fun _ => by rw [one_mul,id])
  refine (separated hS D hv hz).congr' ?_
  filter_upwards [hb] with x h
  exact congrArg (fun y => y/timescale hS D v Γ x) h

end Kpz.ThermalPressure.Kernel.Onset
