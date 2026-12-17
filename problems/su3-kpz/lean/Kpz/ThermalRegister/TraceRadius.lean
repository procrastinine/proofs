import Kpz.ThermalRegister.TraceLocal

/-!
# An error proportional to the support radius

A box of radius Kr incurs an exponentially small boundary error
and a sweep error of order r times the commutator bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Train

variable {d K r : ℕ} [NeZero d]
    {ε q C : ℝ} (η : Bond d) (β D : ℝ)

def sitesPrice (d K : ℕ) :=
  1 + (2*(K:ℝ)+3) * (Fintype.card (Fin d × Fin d) : ℝ)^2

lemma sitesPrice_one (d K : ℕ) : 1 ≤ sitesPrice d K :=
  le_add_of_nonneg_right (by positivity)

lemma window_sites (d K : ℕ) (hr : 1 ≤ r) {t : ℝ} (ht : t ≤ ε) (he : 0 ≤ ε) :
    t + rowLoss d (edges (K*r)+1) ε ≤ sitesPrice d K * (r * ε) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hf : (edges (K*r)+1:ℕ) ≤ ((2*K+3)*r) := by unfold edges; nlinarith
  have hx : ((edges (K*r)+1:ℕ):ℝ) ≤ (2*(K:ℝ)+3)*r := by exact_mod_cast hf
  unfold rowLoss
  refine (add_le_add (ht.trans (le_mul_of_one_le_left he hr'))
    (mul_le_mul_of_nonneg_right hx (FreshGate.loss_nonneg _ he))).trans_eq ?_
  unfold sitesPrice FreshGate.loss
  ring

def radiusPrice (K : ℕ) (C : ℝ) :=
  (pullCap η β D + splitCost η β D ^ 2) * C + rowCost η β D * sitesPrice d K

lemma radiusPrice_nonneg (K : ℕ) (hc : 0 ≤ C) : 0 ≤ radiusPrice η β D K C := by
  have hp := pullCap_nonneg η β D
  have hh := rowCost_nonneg η β D
  have ho := zero_le_one.trans (sitesPrice_one d K)
  unfold radiusPrice
  positivity

lemma radius_bound (K : ℕ) (hc : 0 ≤ C) (hr : 1 ≤ r) (hq : 2 ≤ q)
    {t : ℝ} (ht : t ≤ ε) (he : 0 ≤ ε) :
    (pullCap η β D + splitCost η β D ^ 2) * (C*(1/q)^r) +
      rowCost η β D * (t + rowLoss d (edges (K*r)+1) ε) ≤
      radiusPrice η β D K C * (r*ε + (1/q)^r) := by
  have hp := pullCap_nonneg η β D
  have hh := rowCost_nonneg η β D
  have ho := zero_le_one.trans (sitesPrice_one d K)
  have hq' : 0 < q := by linarith
  unfold radiusPrice
  conv_rhs => rw [add_mul,mul_assoc (_+_) C,mul_assoc (rowCost _ _ _) (sitesPrice _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc) (by positivity))
    (mul_le_mul_of_nonneg_left ((window_sites d K hr ht he).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ho)) hh)

lemma leak_allowance {P x y d' a L : ℝ} (hp : 0 ≤ P) (hl : 0 ≤ L) (ha : 0 < a)
    (hd : d' = a / (P*(1+L)+1)) :
    P * (x + d' + L * (y + d')) ≤ P * (x + L*y) + a := by
  have h₀ : 0 < P*(1+L)+1 := by positivity
  have hb : 0 < d' := hd.symm ▸ div_pos ha h₀
  have ht : d' * (P*(1+L)+1) = a := by rw [hd,div_mul_cancel₀ _ h₀.ne']
  linarith only [ht,hb]

end Kpz.ThermalTransport.Train
