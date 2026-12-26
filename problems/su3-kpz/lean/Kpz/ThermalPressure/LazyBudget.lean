import Kpz.ThermalPressure.LazyCutoff

/-!
# A common logarithmic price on all tested arcs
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


variable {δ σ B W : ℝ}

lemma budget_floor (hw : 0 ≤ W) (hc : 1+2*W ≤ C) (hL : 1 ≤ L) :
    512*(1+2*W)*(1+log L)^3 ≤ budget (4*C) L := by
  have hp : 1 ≤ C := by linarith
  have hl : 0 ≤ 1+log L := by linarith [log_nonneg hL]
  have hh : (1+log L)^3 ≤ (1+log L)^5 :=
    pow_le_pow_right₀ (by linarith [log_nonneg hL]) (by norm_num)
  unfold budget
  refine mul_le_mul ?_ hh (by positivity) (by positivity)
  nlinarith only [hc,hp,mul_nonneg (Real.exp_pos (2:ℝ)).le (sq_nonneg C)]

lemma budget_terms (hw : 0 ≤ W) (hc : 1+2*W ≤ C) (hL : 1 ≤ L) :
    1 ≤ budget (4*C) L ∧ 2*W ≤ budget (4*C) L ∧
    log L + 2 ≤ budget (4*C) L ∧
    1024*W*(log L)^2 + 512 ≤ budget (4*C) L := by
  have hf := budget_floor hw hc hL
  have hl := log_nonneg hL
  have h₀ := mul_nonneg hw hl
  have h₁ := mul_nonneg hw (sq_nonneg (log L))
  have h₂ := pow_nonneg hl 3
  have h₃ := mul_nonneg hw h₂
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hf,hl,hw,h₀,h₁,h₂,h₃,sq_nonneg (log L)]

lemma budget_high (hw : 0 ≤ W) (hc : 1+2*W ≤ C) (hL : 1 ≤ L) (hd : 0 < δ)
    (hB : B+32*δ*W ≤ δ*L) :
    64 * (2*(log L)^2*(8*δ*W) + (8/L)*(2*(8*δ*W)+B)) ≤ δ*budget (4*C) L := by
  have hl : 0 < L := by linarith
  have ha : (8/L)*(2*(8*δ*W)+B) ≤ 8*δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]
    linarith only [hB,mul_nonneg hd.le hw]
  linarith only [ha,mul_le_mul_of_nonneg_left (budget_terms hw hc hL).2.2.2 hd.le]

lemma budget_error (hL : 1 ≤ L) (hd : 0 < δ)
    (hB : B+32*δ*W ≤ δ*σ^2*L) :
    4096*(secantStep L)^2*(B+4*(8*δ*W)) ≤ δ*σ^2 := by
  have hl : 0 < L := by linarith
  rw [show 4096 * (secantStep L)^2 = (L^2)⁻¹ by
    unfold secantStep; field_simp; ring,inv_mul_le_iff₀ (by positivity)]
  linarith only [hB,mul_le_mul_of_nonneg_left
    (show L ≤ L^2 by nlinarith) (show 0 ≤ δ*σ^2 by positivity)]

lemma budget_ready (hc : 1+2*waveMass G.equilibrium e ≤ C)
    (hL : 1 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1) (hb : 1 ≤ B)
    (hB : B+32*δ*waveMass G.equilibrium e ≤ δ*L)
    (he : B+32*δ*waveMass G.equilibrium e ≤ δ*σ^2*L) :
    Cost G.equilibrium e δ σ B L (secantStep L) (budget (4*C) L) ∧
      log B + 2 ≤ budget (4*C) L := by
  have hw := waveMass_nonneg G.equilibrium e
  have hbl : B ≤ L := by nlinarith
  obtain ⟨hk,hk',hlog,_⟩ := budget_terms hw hc hL
  obtain ⟨h,h'⟩ := secantStep_bounds hL
  exact ⟨⟨h,h',hL,hk,hk',budget_high hw hc hL hd hB,budget_error hL hd he⟩,
    (add_le_add_left (Real.log_le_log (by linarith : 0 < B) hbl) _).trans hlog⟩

end HalfLine

end Kpz.ThermalPressure

