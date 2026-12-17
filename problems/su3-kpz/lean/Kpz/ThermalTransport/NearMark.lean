import Kpz.ThermalTransport.InsideBand

/-!
# One marked bond for the whole interior band

The true cut is at the start of the marked block. Its displacement
to the left is at most the width of the mark, so on every short mark
a single deterministic length suffices for the tracial band estimate.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Renewal
open Auxiliary

variable {d n m s i j k L c r l a w : ℕ} [NeZero d] {η : Bond d} {β M : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}

theorem average_band_front (Z : Obs d 2) (x : ℝ) (ρ : Matrix α α ℂ)
    (hl : L ≤ c) (hr : c+L+2 ≤ w+1) (hm : w+1 ≤ m) :
    averagedSweep R ρ (bandAt Z x L c m) =
      padL d 0 m 0 (w+1) (averagedSweep R ρ (bandAt Z x L c (w+1))) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  have he := bandAt_pad Z x hl hr (by omega : 0+(w+1) ≤ w+1+b)
  rw [zero_add] at he
  rw [← he]
  exact averaged_front R _ _ b

theorem conditional_band {X : Obs d (a+m)} (hx : Within X i j) (ha : 1 ≤ a) (hi : a ≤ i)
    (hj : j ≤ a+m) (Z : Obs d 2) (x : ℝ) (D : Obs d m) (hl : L ≤ c)
    (hr : c+L+2 ≤ w+1) (hm : w+1 ≤ m)
    (hb : ∀ f : ℕ, freeNorm η β (averagedSweep R (incomingDensity η β R f)
      (bandAt Z x L c (w+1))) ≤ M) :
    ∃ W : Obs d (a+m), freeNorm η β W ≤ correctionBound η (β/2)^4 * M ∧
      ntr (tensor (freeState η β a) D * (Xᴴ * R.TcU (bandAt Z x L (a+c) (a+m)))) =
      ntr (tensor (freeState η β a) D * (Xᴴ * W)) := by
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨X₀,hX₀⟩ := hx (a+1) m hi hj le_rfl
    let ρ := incomingDensity η β R a
    let Y := bandAt Z x L c m
    refine ⟨back (a+1) m (averagedSweep R ρ Y),?_,?_⟩
    · unfold Y
      rw [average_band_front Z x ρ hl hr hm,back,pad_nested le_rfl (by omega),add_zero]
      cases m with
      | zero => omega
      | succ m =>
        exact (freeNorm_pad (n := a+1+m) _ _ (by omega) _).trans
          (mul_le_mul_of_nonneg_left (hb a) (by positivity))
    rw [hX₀,← bandAt_pad Z x hl (hr.trans hm) le_rfl]
    exact incoming_replace η β R D X₀ Y a

theorem near_mark {X : Obs d n} {u : Mark} (he : l+r+2 = n)
    (hm : u ∈ fitting l r) (hk : Mark.width u ≤ k) (ha : k < l)
    (hx : Within X i j) (hi : l ≤ i) (hj : j ≤ n) (Z : Obs d 2) (x : ℝ)
    (hl : L ≤ c) (hr : c+k+L+2 ≤ w+1) (hw : l+(w+1) ≤ n)
    (hb : ∀ o : ℕ, L ≤ o → o+L+2 ≤ w+1 → ∀ f : ℕ,
      freeNorm η β (averagedSweep R (incomingDensity η β R f)
        (bandAt Z x L o (w+1))) ≤ M) :
    ∃ W : Obs d n, freeNorm η β W ≤ correctionBound η (β/2)^4 * M ∧
      ntr (density η β l r n u * (Xᴴ * R.TcU (bandAt Z x L (l+c) n))) =
      ntr (density η β l r n u * (Xᴴ * W)) := by
  obtain ⟨hl',hr'⟩ := (fit_iff _ _ _).mp hm
  have hlen : (l-Mark.left u)+(Mark.width u+(r-Mark.right u)) = n := by
    unfold Mark.width; omega
  have hu : Mark.left u ≤ k := by unfold Mark.width at hk; omega
  clear he
  subst n
  rw [density_first,show l+c = l-Mark.left u+(Mark.left u+c) by omega]
  exact conditional_band hx (by omega) (by omega) hj Z x _ (by omega)
    (by omega : Mark.left u+c+L+2 ≤ w+1) (by omega) (hb _ (by omega) (by omega))

end Kpz.ThermalTransport.Renewal
