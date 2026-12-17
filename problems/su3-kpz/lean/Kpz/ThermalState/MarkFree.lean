import Kpz.ThermalState.MarkAmbient

/-!
# Exact conditional Gibbs formula at a bond

At fixed interval length, the two outer intervals are independent
ordinary free Gibbs states. Conditioning on a particular marked
configuration includes one renewal factor for each of them. The
matrix identity gives the corresponding formula for every linear
measurement of the entire interval.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- Marks that fit in the specified free margins. -/
def fitting (l r : ℕ) : Finset Mark :=
  let R := range (l+1) ×ˢ range (r+1)
  R.image Sum.inl ∪ R.image Sum.inr

theorem fit_iff (l r : ℕ) (m : Mark) :
    m ∈ fitting l r ↔ Mark.left m ≤ l ∧ Mark.right m ≤ r := by
  rcases m with ⟨i,j⟩|⟨i,j⟩ <;>
    simp [fitting, Mark.left, Mark.right]

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β))

theorem free_mark_state (l r : ℕ) :
    ((law η β S).u (l+r+2):ℂ) • freeState η β (l+r+2) =
      ∑ m ∈ fitting l r, (law η β S).bridge l r m •
        (Mark.ambient η β l r m).atLength (l+r+2) := by
  apply ext_word
  intro x
  rw [Matrix.smul_mul, ntr_smul, freeState_eval, ← total, full_product,
    tsum_eq_sum (s := fitting l r), Finset.sum_mul, ntr_sum]
  · refine sum_congr rfl fun m hm => ?_
    obtain ⟨hl,hr⟩ := (fit_iff _ _ _).mp hm
    rw [Matrix.smul_mul, ntr_smul, Segment.length_eval _ (Mark.ambient_length η β hl hr)]
  · intro m hm
    rw [Law.bridge_invalid _ _ _ _ (mt (fit_iff _ _ _).mpr hm), zero_mul]

/-- A complex linear test may depend on the total length. -/
theorem free_mark_apply (F : ∀ n : ℕ, Obs d n →ₗ[ℂ] ℂ) (l r : ℕ) :
    ((law η β S).u (l+r+2):ℂ) * F (l+r+2) (freeState η β (l+r+2)) =
      ∑' m, (law η β S).bridge l r m *
        F (Mark.ambient η β l r m).len (Mark.ambient η β l r m).mat := by
  rw [← smul_eq_mul, ← map_smul, free_mark_state, map_sum, tsum_eq_sum (s := fitting l r)]
  · refine sum_congr rfl fun m hm => ?_
    obtain ⟨hl,hr⟩ := (fit_iff _ _ _).mp hm
    rw [map_smul, smul_eq_mul]
    have h (P : Segment d) (n : ℕ) (he : P.len = n) :
        F n (P.atLength n) = F P.len P.mat := by
      subst n; simp [Segment.atLength]
    rw [h _ _ (Mark.ambient_length η β hl hr)]
  · intro m hm
    rw [Law.bridge_invalid _ _ _ _ (mt (fit_iff _ _ _).mpr hm), zero_mul]

/-- Pointwise convergence on every fixed mark suffices for the free
observable, with only a polynomial bound in the marked width. -/
theorem free_mark_limit (F : ℕ → ∀ n : ℕ, Obs d n →ₗ[ℂ] ℂ)
    {l r : ℕ → ℕ} {g : Mark → ℂ} {C : ℝ} {k : ℕ}
    (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop) (hc : 0 ≤ C)
    (hb : ∀ n m, Mark.left m ≤ l n → Mark.right m ≤ r n →
      ‖F n (Mark.ambient η β (l n) (r n) m).len (Mark.ambient η β (l n) (r n) m).mat‖ ≤
        C * (Mark.width m:ℝ)^k)
    (ht : ∀ m, Tendsto (fun n =>
      F n (Mark.ambient η β (l n) (r n) m).len (Mark.ambient η β (l n) (r n) m).mat)
        atTop (𝓝 (g m))) :
    Tendsto (fun n => F n (l n+r n+2) (freeState η β (l n+r n+2))) atTop
      (𝓝 (∑' m, ((law η β S).mark m:ℂ) * g m)) :=
  (law η β S).moving_limit hl hr hc hb ht (fun n => free_mark_apply η β S (F n) _ _)

end Kpz.ThermalState.Block
