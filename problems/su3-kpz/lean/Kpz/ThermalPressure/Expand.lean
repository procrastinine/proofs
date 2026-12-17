import Kpz.ThermalPressure.Control

/-!
# End expansion on an arbitrary affine line of thermal couplings
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : RowIndex k → Curve d}
    {η θ : Bond d} {t : ℝ} {r C : ℝ} {A B : ι → One d} {b : ℂ}
    {T : ∀ i, ι → Mat (P i).Aux}

lemma transfer {f q : ℂ → ℂ} {J : ℝ → ℂ} {i : RowIndex k} {w L : ℂ} {M : ℝ}
    {Z : ℝ → Family k} (e : Estimate f q M)
    (h : LocalLine (fun s => Z s i w) t f) (hn : Z t i w ≠ 0)
    (hq : q 0 = J t * L ∧ deriv q 0 = deriv J t * L ∧
      deriv (deriv q) 0 = deriv (deriv J) t * L) :
    ‖Z t i w - 1 - J t * L‖ ≤ M ∧
    ‖Fusion.first Z t i w - deriv J t * L‖ ≤ M ∧
    ‖Fusion.second Z t i w - deriv (deriv J) t * L‖ ≤ M := by
  rw [← hq.1,←hq.2.1,←hq.2.2]
  have h₁ : slope f = Fusion.first Z t i w := h.first_log
  have h₂ : bend f = Fusion.second Z t i w := h.second_log hn
  exact ⟨h.value ▸ e.constant,h₁ ▸ e.linear,h₂ ▸ e.quadratic⟩

lemma pricing_nonneg (hr : 0 < r) (hc : 1 ≤ C) {K : ℝ} (hk : 0 < K) :
    0 ≤ pricing r C K 1 := by
  have h := zero_le_one.trans (cauchyCost_min hr)
  unfold pricing
  positivity

theorem ControlledEnds.expand (h : ControlledEnds P A B t T)
    (ht : ∀ i j l, ntr (T i j * T i l) = if j=l then (variance i:ℂ)*b else 0)
    (hZ : Fusion.Regular (family η θ P)) :
    ExpansionAlong (family η θ P) (energy η θ b A B) t := by
  obtain ⟨r,C,hc⟩ := common_disk (affineBond η θ t) θ
  obtain ⟨K,L,hK,hu⟩ := h.bound
  let M := pricing r C K 1
  let W := max L (16*C*K)
  have hm : 0 ≤ M := pricing_nonneg hc.radius hc.cost hK
  let J := energy η θ b A B
  let Z := family η θ P
  suffices ∀ i w, Jet.Strip.inside w → W ≤ scale i w →
    ‖Z t i w - 1 - J t * leading i w‖ ≤ M * width i^2 / scale i w^5 ∧
    ‖Fusion.first Z t i w - deriv J t * leading i w‖ ≤ M * width i^2 / scale i w^5 ∧
    ‖Fusion.second Z t i w - deriv (deriv J) t * leading i w‖ ≤ M * width i^2 / scale i w^5 from
    ⟨⟨M,W,hm,fun i w hw hs => (this i w hw hs).1⟩,
      ⟨M,W,hm,fun i w hw hs => (this i w hw hs).2.1⟩,
      ⟨M,W,hm,fun i w hw hs => (this i w hw hs).2.2⟩⟩
  intro i w hw hs
  obtain ⟨hl,hk⟩ := max_le_iff.mp hs
  have hp := hu i w hw hl
  have hf := gauge_line (P i) w hc
    (hp.actual.trans (hp.small.trans (by norm_num)))
  have he := hc.estimate hp (quadratic_small hc hK hk)
  have ht' := magnitude_pos i w
  have ht₁ := magnitude_le i w
  have ht₂ := ht₁.trans (inv_le_one_of_one_le₀ (scale_one i w))
  have hd := pricing_bound hc.radius hc.cost hK.le ht'.le ht₂ ht₁
  rw [magnitude_square,←mul_div_assoc] at hd
  exact transfer (Z:=Z) (i:=i) (w:=w) (J:=J) (L:=leading i w)
    (he.mono hd) hf (hZ.nonzero t i w hw) (density_eq (A:=A) (B:=B) hc (ht i) w)

end Kpz.ThermalPressure
