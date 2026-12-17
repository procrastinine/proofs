import Kpz.ThermalPressure.LazyRows

/-!
# Simultaneous control of cut differences on the momentum window
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Joint Joint.RowFamily Real Kpz.Profile Kpz.Profile.Cut
open Scatter.Cell RowSum Jet.Strip
open Kpz.ThermalState.Fusion

variable {b : ℕ} {e : G.form.H} {F : RowFamily G.equilibrium e b}
  {Y : RowIndex b → ℂ → G.form.H} {L M U C r : ℝ}


lemma secantStep_bounds (hL : 1 ≤ L) : 0 < secantStep L ∧ secantStep L ≤ 1/8 := by
  have hl : 0 < L := by linarith
  exact ⟨by unfold secantStep; positivity,
    by rw [secantStep,← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem LeftRows.increments (g : LeftRows G F Y C) (hL : 1 ≤ L) (hr : 256*C*r ≤ L)
    (M : ℝ) : IncrementDecay F Y M r (secantStep L) (budget (4*C) L) := by
  have hc := g.large
  have hc' : 1 ≤ 4*C := by linarith
  have hp : 0 < C := by linarith
  have small (i : RowIndex b) (x : ℝ) (hx : width i+|x| ≤ r) :
      4*C*(width i+|x|) ≤ L ∧ width i+|x| ≤ L := by
    have hu := scale_large i x
    have hh := mul_le_mul_of_nonneg_left hx hp.le
    constructor <;> nlinarith
  constructor
  · intro i _ x hx
    obtain ⟨h₁,h₂⟩ := small i x hx
    have hu := scale_large i x
    have ht : 1 ≤ width i := by unfold width; simp
    apply ((g.single i x).enlarge (D:=4*C) (V:=width i+|x|) hc hu
      (by nlinarith)).decays hc' hu ht hL h₁
    have h := g.allowance_control hu h₂
    exact (g.size i x).trans (mul_le_mul_of_nonneg_right (h.1.trans h.2) (by linarith))
  · intro i _ x hx
    obtain ⟨h₁,h₂⟩ := small i x hx
    have hu := scale_large i x
    apply (g.adjacent_cut i x).decays hc' hu le_rfl hL h₁
    rw [mul_one]
    exact (g.adjacent i x).trans (g.allowance_control hu h₂).2
  · intro i _ x hx
    obtain ⟨h₁,h₂⟩ := small i x hx
    obtain ⟨ht,h₀⟩ := secantStep_bounds hL
    have hu := scale_large i x
    have hs : secantStep L ≤ 1 := by linarith
    apply (g.secant_cut i x ht hs).scaled hc' hu le_rfl hL h₁
    · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,secantStep,inv_inv]
      have ha : 256*C*(width i+|x|) ≤ L :=
        (mul_le_mul_of_nonneg_left hx (by positivity)).trans hr
      linarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ L)]
    · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_one,
        inv_mul_le_iff₀ ht]
      exact (g.difference i x _ ht hs).trans
        (mul_le_mul_of_nonneg_left (g.allowance_control hu h₂).2 ht.le)
  · intro i _ x hx t ht
    obtain ⟨h₁,h₂⟩ := small i x hx
    have hu := scale_large i x
    obtain ⟨v,hv,hw,hs⟩ := g.paired i x t ht
    refine ⟨v,hv,?_⟩
    apply (hw.enlarge (D:=4*C) (V:=width i+|x|) hc hu (by nlinarith)).decays hc' hu le_rfl hL h₁
    rw [mul_one]
    exact hs.trans (g.allowance_control hu h₂).2

end HalfLine

end Kpz.ThermalPressure

