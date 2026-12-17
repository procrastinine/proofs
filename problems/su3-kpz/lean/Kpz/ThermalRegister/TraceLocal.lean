import Kpz.ThermalRegister.TraceWindow

/-!
# Transfer of local and full half-space estimates

The two cut metrics are compared through the common split
Hamiltonian. Only the tested vector needs to be local in the
result for the full half-space.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Train

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    (T : Train η R) (W : Train η S) (β : ℝ) (b : Bool)
    {D : ℝ} {F : Gate (α × γ) d} {Z : Train η F}
    {r m K : ℕ} {M a C q : ℝ}

def windowCost (η : Bond d) (β D : ℝ) :=
  (freeCost η β D ^ 2 * correctionBound η (β/2)^4)^2

lemma windowCost_nonneg (η : Bond d) (β D : ℝ) : 0 ≤ windowCost η β D := sq_nonneg _

theorem local_opposite (hT : T.B ≤ D) (hW : W.B ≤ D) (hZ : Z.B ≤ D)
    (hz : T.paired W b (edges m) (m+2) = Z.centre m)
    (hc : EntryControl R ε) (he : 0 ≤ ε) (ha : 0 ≤ a)
    (h₀ : W.WindowMatch β r m n a) (h₁ : Z.WindowMatch β r m n a)
    (hrm : r ≤ m) (hmn : m ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (hc₀ : (pullCap η β D + splitCost η β D ^ 2) * a +
        rowCost η β D * (T.B + rowLoss d (edges m+1) ε) ≤ p)
    {A : Joint γ d (edges n+1)} (hx : Middle n r A)
    (hm : W.rms β n A ≤ M) (hd : 0 ≤ C) (ht : W.TestBound β (!b) A C)
    (B : Joint (α × γ) d (edges n+1)) (hb : Half (!b) (n+2) B)
    (hy : Middle n r B) :
    ‖gibbs (Z.centre n) β (Bᴴ * insertSide R b (n+2) A)‖ ≤
      windowCost η β D * (p * M + splitCost η β D ^ 2 * C) * Z.rms β n B := by
  obtain ⟨X,hX,rfl⟩ := hx.compress hrm hmn
  obtain ⟨Y,hY,rfl⟩ := hy.compress hrm hmn
  let E := freeCost η β D ^ 2 * correctionBound η (β/2)^4
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _) (by positivity)
  have hY' := (boxPad_half hmn _ _).mp hb
  have h₃ := T.trace_window W β b hT hW hZ hz hc he ha h₀ h₁ hmn hX hY hY'
  have h₄ := ht (boxPad m n (meanTest Y)) ((boxPad_half hmn _ _).mpr (meanTest_half hY'))
  have h₅ := (W.boxPad_rms_rev β hW hmn X).trans (mul_le_mul_of_nonneg_left hm hE)
  have h₆ := Z.boxPad_rms_rev β hZ hmn Y
  have hA := W.rms_nonneg β m X
  have hB := Z.rms_nonneg β m Y
  have h₇ := (W.boxPad_rms β hW hmn (meanTest Y)).trans (mul_le_mul_of_nonneg_left
    ((W.meanTest_rms β hW hZ Y).trans (mul_le_mul_of_nonneg_left h₆ (sq_nonneg _))) hE)
  have h₈ := h₃.trans (mul_le_mul (mul_le_mul hc₀ h₆ hB hp) h₅ hA
    (mul_nonneg hp (hB.trans h₆)))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₈ (h₄.trans
    (mul_le_mul_of_nonneg_left h₇ hd))).trans_eq ?_)
  unfold windowCost
  ring

/-- Price of passing from local pairings to the full half-space. -/
def testPrice (η : Bond d) (β D q L : ℝ) :=
  splitCost η β D ^ 2 * windowCost η β D * (L + splitCost η β D ^ 2) +
    sliceCost η β D q * pullCap η β D

lemma testPrice_nonneg (η : Bond d) (β D : ℝ) (hq : 2 ≤ q) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ testPrice η β D q L := by
  have hw := windowCost_nonneg η β D
  have hs := sliceCost_pos η β D q (by linarith)
  have hp := pullCap_nonneg η β D
  unfold testPrice
  positivity

theorem full_opposite (hT : T.B ≤ D) (hW : W.B ≤ D) (hZ : Z.B ≤ D) (hF : Z.FixedEnds)
    (hz : ∀ k, T.paired W b (edges k) (k+2) = Z.centre k)
    (hc : EntryControl R ε) (he : 0 ≤ ε) (ha : 0 ≤ a)
    (h₀ : W.WindowMatch β r m n a) (h₁ : Z.WindowMatch β r m n a)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    {L : ℝ} (hL : 0 ≤ L)
    (hc₀ : (pullCap η β D + splitCost η β D ^ 2) * a +
        rowCost η β D * (T.B + rowLoss d (edges m+1) ε) ≤ L * (r * ε + (1/q)^r))
    {A : Joint γ d (edges n+1)} (hx : Middle n r A)
    (hm : W.rms β n A ≤ M) (hd : 0 ≤ C) (ht : W.TestBound β (!b) A C) :
    Z.TestBound β (!b) (insertSide R b (n+2) A)
      (testPrice η β D q L * (C + (r * ε + (1/q)^r) * M)) := by
  have hM := (W.rms_nonneg β n A).trans hm
  have hp := pullCap_nonneg η β D
  have hw := windowCost_nonneg η β D
  have hq' : 0 < q := by linarith
  have hs := sliceCost_pos η β D q hq'
  have hu := T.local_opposite W β b hT hW hZ (hz m) hc he ha h₀ h₁ hrm hmn
    (by positivity) hc₀ hx hm hd ht
  have hrn : r ≤ edges n := by unfold edges; omega
  have hi := (T.insert_bound W β b (hz n) A).trans
    (mul_le_mul (pullPrice_le β hT hW) hm (W.rms_nonneg _ _ _) hp)
  refine (hF.test_of_local β hZ hq hr hrn (hx.insert R b) (by positivity) hu).mono ?_
  have hm₁ : L * (r * ε + (1/q)^r) * M + splitCost η β D ^ 2 * C ≤
      (L + splitCost η β D ^ 2) * (C + (r * ε + (1/q)^r) * M) := by
    rw [add_mul, mul_assoc L]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) hL)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have hm₂ : (1/q)^r * M ≤ C + (r * ε + (1/q)^r) * M :=
    le_add_of_nonneg_of_le hd (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hM)
  unfold testPrice
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc (_ * _),mul_assoc (splitCost _ _ _ ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm₁ hw) (sq_nonneg _)
  · refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left hm₂ (mul_nonneg hs.le hp)

end Kpz.ThermalTransport.Train
