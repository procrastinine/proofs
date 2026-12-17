import Kpz.ThermalRegister.TraceLinear
import Kpz.ThermalRegister.TracePadding
import Kpz.ThermalRegister.CutBoxCompare
import Kpz.ThermalRegister.CutCenterSeries

/-!
# Keeping the volume cost local

Compare two Gibbs pairings on the same finite window, one before
and one after adding the register. Only the smaller box contributes
to the factor proportional to the number of sites crossed.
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

/-- Comparison of the Gibbs pairing on a specified local subspace
between two boxes. The radius is counted in physical sites. -/
def WindowMatch (T : Train η R) (β : ℝ) (r m n : ℕ) (a : ℝ) : Prop :=
  ∀ X Y : Joint α d (edges m+1), Middle m r X → Middle m r Y →
    ‖gibbs (T.centre n) β ((boxPad m n X)ᴴ * boxPad m n Y) -
      gibbs (T.centre m) β (Xᴴ * Y)‖ ≤ a * T.rms β m X * T.rms β m Y

theorem trace_window (hT : T.B ≤ D) (hW : W.B ≤ D) (hZ : Z.B ≤ D)
    (hz : T.paired W b (edges m) (m+2) = Z.centre m)
    (hc : EntryControl R ε) (he : 0 ≤ ε) (ha : 0 ≤ a)
    (h₀ : W.WindowMatch β r m n a) (h₁ : Z.WindowMatch β r m n a)
    (hmn : m ≤ n) {A : Joint γ d (edges m+1)} {B : Joint (α × γ) d (edges m+1)}
    (hx : Middle m r A) (hy : Middle m r B) (hb : Half (!b) (m+2) B) :
    ‖gibbs (Z.centre n) β ((boxPad m n B)ᴴ * insertSide R b (n+2) (boxPad m n A)) -
      gibbs (W.centre n) β ((boxPad m n (meanTest B))ᴴ * boxPad m n A)‖ ≤
      ((pullCap η β D + splitCost η β D ^ 2) * a +
        rowCost η β D * (T.B + rowLoss d (edges m+1) ε)) *
        Z.rms β m B * W.rms β m A := by
  have hA := W.rms_nonneg β m A
  have hB := Z.rms_nonneg β m B
  have hi := (T.insert_bound W β b hz A).trans
    (mul_le_mul_of_nonneg_right (pullPrice_le β hT hW) hA)
  have hr := W.meanTest_rms β hW hZ B
  have hf := (h₁ B _ hy (hx.insert R b)).trans
    (mul_le_mul_of_nonneg_left hi (mul_nonneg ha hB))
  rw [boxPad_insert R b hmn] at hf
  have hg := (h₀ _ A hy.mean hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr ha) hA)
  rw [norm_sub_rev] at hg
  have hh := T.trace_linear W β b hT hW hZ hz hc he A B hb
  have ht := norm_add_le
    (gibbs (Z.centre n) β ((boxPad m n B)ᴴ * insertSide R b (n+2) (boxPad m n A)) -
      gibbs (Z.centre m) β (Bᴴ * insertSide R b (m+2) A))
    (gibbs (Z.centre m) β (Bᴴ * insertSide R b (m+2) A) -
      gibbs (W.centre m) β ((meanTest B)ᴴ * A))
  rw [sub_add_sub_cancel] at ht
  rw [← sub_add_sub_cancel _ (gibbs (W.centre m) β ((meanTest B)ᴴ * A))]
  exact (norm_add_le _ _).trans ((add_le_add (ht.trans (add_le_add hf hh)) hg).trans_eq
    (by ring))

end Kpz.ThermalTransport.Train
