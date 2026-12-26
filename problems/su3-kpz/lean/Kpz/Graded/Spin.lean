import Kpz.Graded.Reversal
import Kpz.Graded.Window
import Kpz.Transport.WindowMoment

/-!
# Transport bounds for spins in either colour block

A charge supported on a single block has the same spectral and spatial
measurements after reversing the grading. This allows us to choose the
bosonic block when constructing the auxiliary registers.
-/

noncomputable section

open Matrix MeasureTheory Set Filter Topology Kpz.Setting Kpz.Transport

namespace Kpz.Graded

variable {d : ℕ} [NeZero d] {odd : Fin d → Prop} [DecidablePred odd]
  {q : Matrix (Fin d) (Fin d) ℂ}

/-- All nonzero entries are in the even block, or all are in the odd block. -/
def OneBlock (odd : Fin d → Prop) (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  OnEven odd q ∨ ∀ a b, q a b ≠ 0 → odd a ∧ odd b

omit [NeZero d] in
lemma OneBlock.block (hq : OneBlock odd q) : Block odd q := by
  rcases hq with h | h
  · exact h.block
  · exact fun a b hab => iff_of_true (h a b hab).1 (h a b hab).2

theorem spin_lower (hq : OneBlock odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    (∃ c > 0, ∃ δ > 0, ∀ v k : ℝ, 0 < v → v ≤ δ → Dk k ≤ δ →
      c / max (v ^ ((1 : ℝ) / 3)) (Real.sqrt (Dk k)) ≤ clippedCurrent ((bond odd).Ik q k) v) ∧
    (∃ c > 0, ∃ δ > 0, ∀ k : ℝ, Dk k ≤ δ → c * Dk k ^ ((3 : ℝ) / 2) ≤ ∫ ω, |ω| ∂((bond odd).Sk q k)) ∧
    (∃ c > 0, ∀ᶠ T : ℝ in atTop, c * T ^ ((1 : ℝ) / 3) ≤
      ∫ t in Ioc 0 T, (∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct q t x) / t ^ 2) ∧
    (∃ c > 0, ∃ᶠ t : ℝ in atTop, c * t ^ ((4 : ℝ) / 3) ≤ ∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct q t x) := by
  have hb := hq.block
  rcases hq with h | h
  · exact ⟨clipped_lower h hH h0 hne, first_moment_lower h hH h0 hne,
      average_lower h hH h0 hne, second_moment_frequently h hH h0 hne⟩
  · have ho : OnEven (opposite odd) q :=
      fun a b hab => ⟨not_not.mpr (h a b hab).1, not_not.mpr (h a b hab).2⟩
    simp_rw [Ik_opposite hb hH h0 hne, Sk_opposite hb hH h0 hne, ct_opposite hb]
    exact ⟨clipped_lower ho hH h0 hne, first_moment_lower ho hH h0 hne,
      average_lower ho hH h0 hne, second_moment_frequently ho hH h0 hne⟩

/-- In either block, spin has no zero-frequency atom at any momentum.
The frequency and time bounds are uniform in positive v and t. -/
theorem spin_upper (hq : OneBlock odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    (∀ k, (bond odd).Ik q k {0} = 0) ∧
    (∃ C > 0, ∀ v k : ℝ, 0 < v → ((bond odd).Ik q k (Icc (-v) v)).toReal ≤ C * v ^ ((2 : ℝ)/11)) ∧
    (∃ C > 0, ∀ t : ℝ, 0 < t → (∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct q t x) ≤ C * t ^ ((20 : ℝ)/11)) := by
  have hb := hq.block
  obtain ⟨C, hC, h⟩ : ∃ C > 0, ∀ v k : ℝ, 0 < v →
      ((bond odd).Ik q k (Icc (-v) v)).toReal ≤ C * v ^ ((2 : ℝ)/11) := by
    rcases hq with he | ho
    · exact even_current_upper he hH h0 hne
    · have he : OnEven (opposite odd) q :=
        fun a b hab => ⟨not_not.mpr (ho a b hab).1, not_not.mpr (ho a b hab).2⟩
      simp_rw [Ik_opposite hb hH h0 hne]
      exact even_current_upper he hH h0 hne
  refine ⟨fun k => no_atom_of_window (by norm_num : 0 < (2 : ℝ)/11) (fun v => h v k), ⟨C, hC, h⟩,
    17 * C + 4 * ((bond odd).Ik q 0).real univ, by positivity, fun t ht => ?_⟩
  rw [(bond odd).second_moment_eq (bond_conserves hb) hH hne h0
    (iota_pos_of_trace odd hH hne h0), show (20 : ℝ)/11 = 2 - 2/11 by norm_num]
  exact moment_of_window (by norm_num) (by norm_num) hC.le (fun v => h v 0) ht

end Kpz.Graded
