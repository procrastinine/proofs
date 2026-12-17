import Kpz.ThermalPressure.Poles

/-!
# Replacing a phase pole by the common rectangular denominator
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion

variable {k : ℕ} {i : RowIndex k} {u : ℤ} {w : ℂ}

def atomRate (u : ℤ) (w : ℂ) := read w (atom u)

lemma atom_regular (hu : 2 ≤ u) (hw : Jet.Strip.inside w) :
    AnalyticAt ℂ (atomRate u) w := by
  rw [show atomRate u = pairPhase ((u:ℝ)/2) from funext fun z => read_atom z u]
  have hh : (2:ℝ) ≤ u := by exact_mod_cast hu
  exact (pair_regular (by linarith : 1/2 < (u:ℝ)/2)).analytic _ hw

def loss (i : RowIndex k) (u : ℤ) (j : ℕ) (w : ℂ) :=
  iteratedDeriv j (atomRate u) w - if j = 0 then (u:ℂ) / quadratic i w else 0

lemma loss_eq (hw : poleProduct u w ≠ 0) (i : RowIndex k) (j : ℕ) :
    loss i u j w = (u:ℂ) * atomLoss i.1 (u-((i.2:ℤ)+1)) j i.2 w := by
  have he : atomRate u =ᶠ[𝓝 w] fun z => (u:ℂ) * inversePole (u-((i.2:ℤ)+1)) i.2 z := by
    have hn : ∀ᶠ z in 𝓝 w, poleProduct u z ≠ 0 :=
      (show Continuous (poleProduct u) by unfold poleProduct;fun_prop).continuousAt.eventually
        (isOpen_ne.mem_nhds hw)
    filter_upwards [hn] with z hz
    rw [atomRate,read_atom_product hz,div_eq_mul_inv,inversePole,add_sub_cancel]
  rw [loss,he.iteratedDeriv_eq j,iteratedDeriv_const_mul_field,atomLoss,mul_sub]
  simp only [mul_ite,mul_zero,div_eq_mul_inv]

def CloseGap (i : RowIndex k) (u : ℤ) (D : ℕ) : Prop :=
  2 ≤ u ∧ |u - ((i.2:ℤ)+1)| ≤ D

lemma CloseGap.upper {D : ℕ} (h : CloseGap i u D) :
    ‖(u:ℂ)‖ ≤ (1+(D:ℝ))*width i := by
  have hp : (0:ℝ) ≤ u := by exact_mod_cast (show 0 ≤ u from by linarith [h.1])
  have he : u ≤ (i.2:ℤ) + 1 + D := by linarith [(abs_le.mp h.2).2]
  have hu : (u:ℝ) ≤ width i + D := by unfold width;exact_mod_cast he
  rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  nlinarith [width_one i]

lemma CloseGap.free {D : ℕ} (h : CloseGap i u D)
    (hw : cone i.2 w) (hs : 2*(D:ℝ) ≤ scale i w) :
    poleProduct u w ≠ 0 := by
  by_cases hr : w.re = 0
  · have hu : width i - (D:ℝ) ≤ u := by
      rw [sub_le_iff_le_add]
      have h₁ : (i.2:ℤ)+1 ≤ u + D := by linarith [(abs_le.mp h.2).1]
      unfold width
      exact_mod_cast h₁
    change 8*|w.im| ≤ scale i w at hw
    simp only [scale,hr,abs_zero,add_zero] at hw hs
    have hm : (2:ℝ) ≤ u := by exact_mod_cast h.1
    rw [poleProduct]
    refine mul_ne_zero ?_ ?_ <;> intro he <;>
      have he' := congrArg Complex.im he <;>
      simp [tip,Complex.mul_im] at he' <;>
      linarith [le_abs_self w.im,neg_le_abs w.im]
  · obtain ⟨hl,hr'⟩ := (show RegularPoint w from Or.inl hr).nonzero h.1
    exact mul_ne_zero hr' hl

lemma pole_regular (hw : poleProduct u w ≠ 0) :
    AnalyticAt ℂ (atomRate u) w := by
  have he : atomRate u =ᶠ[𝓝 w] fun z => (u:ℂ)/poleProduct u z := by
    filter_upwards [(show Continuous (poleProduct u) by unfold poleProduct;fun_prop).continuousAt.eventually
      (isOpen_ne.mem_nhds hw)] with z hz using read_atom_product hz
  have ha : AnalyticAt ℂ (poleProduct u) w := by unfold poleProduct;fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => (u:ℂ)) w := analyticAt_const
  exact (hc.div ha hw).congr he.symm

theorem uniform_loss (k m D : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ (i : RowIndex k) (u : ℤ), CloseGap i u D →
      ∀ j : Fin m, ∀ w, cone i.2 w → L ≤ scale i w →
        ‖loss i u j.val w‖ ≤ C * ((scale i w)⁻¹ * magnitude i w) := by
  obtain ⟨C,L,hc,he⟩ := uniform_atomLoss k m D
  refine ⟨(1+D)*C,max L (2*(D:ℝ)),by positivity,?_⟩
  intro i u hu j w hw hs
  have hx := zero_lt_one.trans_le (scale_one i w)
  have ha := (le_div_iff₀ (pow_pos hx 3)).mpr (he i _ hu.2 j w hw ((le_max_left _ _).trans hs))
  rw [loss_eq (hu.free hw ((le_max_right _ _).trans hs)),norm_mul]
  have hp := width_pos i
  exact (mul_le_mul hu.upper ha (norm_nonneg _) (by positivity)).trans_eq
    (by unfold magnitude; field_simp)

end Kpz.ThermalPressure
