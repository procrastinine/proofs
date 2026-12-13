module

public import Quench.Three.Fusion.Zeros
public import Quench.Three.Contour.Chart

/-!
# A logarithmic chart on the microscopic three-state ring

Every closed rectangle from Re t = −1/2 to Re t = 0 strictly above
the real axis fits into a chart if it contains a regular point on the
imaginary axis. This permits comparison with a second endpoint at
any larger height.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell) {t s : ℂ}

open HarmonicBox

theorem translated_germ (hn : 0 < n) (ht : t.re = 0) (i : Fin 4)
    (hi : i ∈ active) :
    ∀ᶠ w in 𝓝 t, (L.recurrence β).plus i w * (L.recurrence β).minus i w =
      1 - (L.recurrence β).X i w := by
  have hm : t-1/2 ∈ strip := by norm_num [strip,ht]
  have hp : t+1/2 ∈ strip := by norm_num [strip,ht]
  have ha := (L.recurrence β).plus_analytic (z := t) (L.field_analytic β hm) i
  have hb := (L.recurrence β).minus_analytic (z := t) (L.field_analytic β hp) i
  have hx := (L.recurrence β).X_analytic (z := t)
    (L.field_analytic β (by simp [strip,ht])) i
  exact germ_on_line ht (ha.mul hb) (analyticAt_const.sub hx)
    fun _ h => L.on_axis β hn h i hi

theorem reciprocal_germ (ht : t.re = 0) (ht' : t.im ≠ 0) (i : Fin 4)
    (hi : i ∉ active) :
    ∀ᶠ w in 𝓝 t, (L.recurrence β).plus i w * (L.recurrence β).minus i w = 1 := by
  have he : i = 0 := by fin_cases i <;> simp [active] at *
  subst i
  have hm : t+1/2 ∈ strip := by norm_num [strip,ht]
  have hc : ContinuousAt (fun w => w+(1:ℂ)/2) t := by fun_prop
  filter_upwards [hc.eventually (L.good_germ β hm (by simpa using ht'))] with w hw
  exact drive_reciprocal hw.nonzero n

theorem good_box {a b : ℝ} (ha : 0 < a) (ht : t ∈ box (-(1/2)) 0 a b) :
    ∀ᶠ w in 𝓝 t, L.Good β w ∧ L.Good β (w+1/2) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := ht
  have hm : t ∈ strip := abs_le.mpr ⟨h₁,by linarith⟩
  have hp : t+1/2 ∈ strip := by simp [strip,abs_le]; constructor <;> linarith
  have ht' : t.im ≠ 0 := (ha.trans_le h₃).ne'
  have hc : ContinuousAt (fun w => w+(1:ℂ)/2) t := by fun_prop
  exact (L.good_germ β hm ht').and (hc.eventually (L.good_germ β hp (by simpa using ht')))

theorem chart (hn : 0 < n) (ht : t.re = 0) (ht' : 0 < t.im)
    (hr : (L.recurrence β).Regular t) {y : ℝ} (hy : t.im ≤ y) :
    ∃ H : (L.recurrence β).Chart, box (-(1/2)) 0 t.im y ⊆ H.U := by
  obtain ⟨U,V,hu,hv,hc,hk,hs,h⟩ := HarmonicBox.expand
    (show -(1/2 : ℝ) ≤ 0 by norm_num) hy (fun _ hz => L.good_box β ht' hz)
  have h₁ : t ∈ U := hk (by norm_num [box,ht,hy])
  have h₂ : t-1/2 ∈ U := hk (by norm_num [box,ht,hy])
  have h₃ := fun w hw => h w (hs hw)
  obtain ⟨H,hH⟩ := (L.recurrence β).chart_rect hu hv hc hs h₁ h₂ hr
    (fun w hw => (h w hw).1.analytic)
    (fun w hw => (L.recurrence β).minus_analytic (z := w) (h w hw).2.analytic)
    (L.zero_left β hn h₃) (L.zero_right β hn h₃)
    (L.translated_germ β hn ht) (L.reciprocal_germ β ht ht'.ne')
  exact ⟨H,hH ▸ hk⟩

theorem constant (hn : 0 < n) (ht : t.re = 0) (ht' : 0 < t.im)
    (hs : s.re = 0) (hy : t.im ≤ s.im) {A P M A' P' M' : Fin 4 → ℂ}
    (h : (L.recurrence β).Logs t A P M) (h' : (L.recurrence β).Logs s A' P' M') :
    ∃ H : (L.recurrence β).Chart, box (-(1/2)) 0 t.im s.im ⊆ H.U ∧
      H.value t A P M = H.value s A' P' M' := by
  obtain ⟨H,hk⟩ := L.chart β hn ht ht' h.regular hy
  refine ⟨H,hk,H.constant ?_ ?_ h h'⟩
  · exact ⟨hk (by norm_num [box,ht,hy]),hk (by norm_num [recurrence,box,ht,hy])⟩
  exact ⟨hk (by norm_num [box,hs,hy]),hk (by norm_num [recurrence,box,hs,hy])⟩

end Level

end Quench.Potts.Three.Spectral
end
