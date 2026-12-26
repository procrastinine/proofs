import Kpz.ThermalState.Embedding
import Kpz.YangianEnergy.Ends

/-!
# Clustering between a middle interval and both ends

After subtracting the mean of a middle observable, two ordinary
clustering estimates suffice when the end operator factors. Expanding
the left end by sites then gives the same estimate for an arbitrary
operator on the two end intervals.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.Setting

namespace Seam

variable {d n p r t : ℕ} [NeZero d] {η : Bond d} {M β : ℝ}

omit [NeZero d] in
lemma pair_identity {H X Y A : Obs d n} (h : Commute A Y) :
    connected H β (X * Y) A =
      connected H β X (ThermalState.centered H β A * Y) +
      gibbs H β X * connected H β A Y := by
  rw [connected, connected, gibbs_centered_mul, mul_assoc, ← h.eq, ThermalState.centered,
    sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, gibbs_sub, gibbs_smul]
  ring

omit [NeZero d] in
def pairing (H : Obs d n) (β : ℝ) (A : Obs d n) : Obs d n →ₗ[ℂ] ℂ where
  toFun X := connected H β X A
  map_add' _ _ := connected_add_left _ _ _ _ _
  map_smul' _ _ := connected_smul _ _ _ _ _

variable (B : Buffer M) (hβ : correctionBound η (β/2) ≤ M)
include hβ

section Field
variable {f : One d} (hf : η.Conserves f) (hh : fᴴ = f)
include hf hh

theorem field_product_decay {X Y A : Obs d (n+1)} (hr : 2*r ≤ n+1) (hp : p ≤ r)
    (ht : t = 0 ∨ p+2*t+1 ≤ r)
    (hx : Before p X) (hy : After (n+1-p) Y)
    (ha : Before (n+1-r) A) (ha' : After r A) :
    ‖connected (fieldEnergy η β f n) 1 (X * Y) A‖ ≤
      (3 * B.coeff * ‖A‖ / B.q^t) * ‖X‖ * ‖Y‖ := by
  let H := fieldEnergy η β f n
  have hH : Hᴴ = H := fieldEnergy_herm η β hh n
  have hq := B.qpos
  have hc := B.coeff_pos
  have h₁ := polarized_decay η univ hf hh B hβ hx ((ha'.centered H 1).mul (hy.weaken (by omega)))
    (by omega) ht
  have h₂ := polarized_decay η univ hf hh B hβ ha hy (by omega)
    (show t = 0 ∨ n+1-r + 2*t + 1 ≤ n+1-p by omega)
  rw [← fieldEnergy_all] at h₁ h₂
  have hm := (norm_mul_le _ Y).trans (mul_le_mul_of_nonneg_right
    (norm_centered_le H 1 hH A) (norm_nonneg _))
  rw [pair_identity (commute_separate ha (hy.weaken (by omega))),
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [add_mul, norm_mul, mul_assoc ‖gibbs H 1 X‖]
  refine (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
    (mul_le_mul (norm_gibbs_le H X 1 hH) h₂ (by positivity) (norm_nonneg _))).trans_eq ?_
  ring

theorem field_ends_decay {Z A : Obs d (n+1)} (hr : 2*r ≤ n+1) (hp : p ≤ r)
    (ht : t = 0 ∨ p+2*t+1 ≤ r)
    (hz : Avoid (fun i => p ≤ i.val ∧ i.val < n+1-p) Z)
    (ha : Before (n+1-r) A) (ha' : After r A) :
    ‖connected (fieldEnergy η β f n) 1 Z A‖ ≤
      (d:ℝ)^(3*p) * (3 * B.coeff * ‖A‖ / B.q^t) * ‖Z‖ := by
  have hq := B.qpos
  have hc := B.coeff_pos
  have he := split_bound (pairing (fieldEnergy η β f n) 1 A)
    (K := 3 * B.coeff * ‖A‖ / B.q^t) (by positivity) (p := p) (by omega)
    (fun X Y hx hy => field_product_decay B hβ hf hh hr hp ht hx hy ha ha') le_rfl Avoid.one hz
  rw [one_mul, norm_one, mul_one] at he
  exact he

end Field

theorem ends_decay {Z A : Obs d (n+1)} (hr : 2*r ≤ n+1) (hp : p ≤ r)
    (ht : t = 0 ∨ p+2*t+1 ≤ r)
    (hz : Avoid (fun i => p ≤ i.val ∧ i.val < n+1-p) Z)
    (ha : Before (n+1-r) A) (ha' : After r A) :
    ‖connected (bondEnergy η univ) β Z A‖ ≤
      (d:ℝ)^(3*p) * (3 * B.coeff * ‖A‖ / B.q^t) * ‖Z‖ := by
  have he := field_ends_decay B hβ (conserves_zero η) conjTranspose_zero hr hp ht hz ha ha'
  simpa only [fieldEnergy_zero,HZ_all,connected,gibbs_scale] using he

end Seam

end Kpz.Yangian.Periodic
