import Kpz.ThermalRegister.CutCentering
import Kpz.ThermalRegister.CutLocalize

/-!
# Two-sided centering on a finite box

For a vector localized to radius r the discarded component is controlled
by its two half leakages. The retained term has exactly the same support
and both full half leakages are smaller than any fixed exponential in r.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

variable [Nonempty α] (β : ℝ) {r : ℕ} {B q : ℝ} {b : Bool}
    {X Y : Joint α d (edges n+1)}

omit [Nonempty α] in
lemma TestBound.mono {T : Train η R} {β D D' : ℝ}
    (h : T.TestBound β b X D) (he : D ≤ D') : T.TestBound β b X D' :=
  fun _ ha => (h _ ha).trans (mul_le_mul_of_nonneg_right he (T.rms_nonneg _ _ _))

omit [Nonempty α] in
lemma TestBound.sub {T : Train η R} {β D D' : ℝ}
    (h : T.TestBound β b X D) (h' : T.TestBound β b Y D') : T.TestBound β b (X-Y) (D+D') := by
  intro A ha
  rw [Matrix.mul_sub,gibbs_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ ha) (h' _ ha))

lemma FixedEnds.test_of_local {T : Train η R} (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ edges n)
    (hx : Middle n r X) {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ A, Half b (n+2) A → Middle n r A →
      ‖gibbs (T.centre n) β (Aᴴ * X)‖ ≤ D * T.rms β n A) :
    T.TestBound β b X (splitCost η β B ^ 2 * D +
      sliceCost η β B q * (1/q)^r * T.rms β n X) := by
  intro A ha
  obtain ⟨M,hM,hm,hk⟩ := h.half_localize β hB hq hr hrn hx ha
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hk ((he M hM.1 hM.2).trans
    (mul_le_mul_of_nonneg_left hm hD))).trans (le_of_eq (by ring)))

lemma FixedEnds.test_zero_local {T : Train η R} (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ edges n)
    (hx : Middle n r X)
    (he : ∀ A ∈ localHalf α d b n r, gibbs (T.centre n) β (Aᴴ * X) = 0) :
    T.TestBound β b X (sliceCost η β B q * (1/q)^r * T.rms β n X) := by
  have hh := h.test_of_local β hB hq hr hrn hx (b:=b) (D:=0) le_rfl
    (fun A ha hm => by rw [he A ⟨ha,hm⟩,norm_zero,zero_mul])
  rwa [mul_zero,zero_add] at hh

lemma FixedEnds.centered_all {T : Train η R} (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ edges n) (hx : Middle n r X) :
    ∃ Y : Joint α d (edges n+1), Middle n r Y ∧ T.rms β n Y ≤ T.rms β n X ∧
      (∀ D : Bool → ℝ, (∀ b, 0 ≤ D b) → (∀ b, T.TestBound β b X (D b)) →
        T.rms β n (X-Y) ≤ (D false+D true) * splitCost η β B ^ 2) ∧
      ∀ b, T.TestBound β b Y (sliceCost η β B q * (1/q)^r * T.rms β n Y) := by
  obtain ⟨Y,hy,hn,he,ho⟩ := T.centre_project_all β hx
  refine ⟨Y,hy,hn,fun D hd ht => (he D hd ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (splitCost_pos _ _ _).le (splitCost_mono _ _ hB) _) (add_nonneg (hd _) (hd _))),?_⟩
  intro b
  refine h.test_zero_local β hB hq hr hrn hy fun A ha => ho A ?_
  cases b
  · exact Submodule.mem_sup_left ha
  · exact Submodule.mem_sup_right ha

lemma FixedEnds.centered {T : Train η R} (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ edges n) (hx : Middle n r X)
    {D : Bool → ℝ} (hd : ∀ b, 0 ≤ D b) (ht : ∀ b, T.TestBound β b X (D b)) :
    ∃ Y : Joint α d (edges n+1), Middle n r Y ∧ T.rms β n Y ≤ T.rms β n X ∧
      T.rms β n (X-Y) ≤ (D false+D true) * splitCost η β B ^ 2 ∧
      ∀ b, T.TestBound β b Y (sliceCost η β B q * (1/q)^r * T.rms β n Y) := by
  obtain ⟨Y,hY,hn,he,ho⟩ := h.centered_all β hB hq hr hrn hx
  exact ⟨Y,hY,hn,he D hd ht,ho⟩

end Train
end Kpz.ThermalTransport
