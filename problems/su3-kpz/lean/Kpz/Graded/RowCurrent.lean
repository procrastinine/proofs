import Kpz.Graded.RowSite

/-!
# Local decay of the spin current

On the first two bonds of a row the current is an approximate
eigenvector with error O(1/s). Only the first site and products with
one or two graded swaps are needed for this estimate.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.LaxFamily

namespace Kpz.Graded

variable {d L : ℕ} [NeZero d] {odd : Fin d → Prop} [DecidablePred odd]
  {s : ℕ} [Nonempty (Sec odd s)] {q : Matrix (Fin d) (Fin d) ℂ}

lemma hn_triangle {α : Type} [Fintype α] [DecidableEq α] (X Y Z : Matrix α α ℂ) :
    hn (X - Z) ≤ hn (X - Y) + hn (Y - Z) := by
  exact (hn_add_le (X - Y) (Y - Z)).trans' (by rw [sub_add_sub_cancel])

lemma row_mul_error {o : ℕ} (hL : o + 2 ≤ L) (hs : 1 ≤ s) (b : ℤ)
    (Y : Matrix (Cfg d L) (Cfg d L) ℂ) (c : ℂ) :
    let T := (gate odd s s).TcU (r := L)
    let H := padL d b L o 2 (bond odd).h
    let E := (2 / s : ℝ) * hn Y + hn (T Y - c • Y)
    hn (T (Y * H) - c • (Y * H)) ≤ E ∧ hn (T (H * Y) - c • (H * Y)) ≤ E := by
  intro T H E
  obtain ⟨hh, hu⟩ := placed_unitary odd hL b
  constructor
  · refine (hn_triangle _ (T Y * H) _).trans (add_le_add (row_right odd s hL hs b Y) ?_)
    rw [← smul_mul_assoc, ← sub_mul, hn_mul_unitary_right hu]
  · refine (hn_triangle _ (H * T Y) _).trans (add_le_add (row_left odd s hL hs b Y) ?_)
    rw [← mul_smul_comm, ← mul_sub]
    exact le_of_eq (by simpa only [hh] using (hn_mul_unitary_left (N := T Y - c • Y) hu))

lemma row_site_error (hq : Block odd q) (hs : 1 ≤ s) {c : ℂ} (he : siteMap (gate odd s s) q = c • q)
    {o : ℕ} (hL : o + 2 ≤ L) (ho : o ≤ 1) (b : ℤ) :
    let T := (gate odd s s).TcU (r := L)
    let Y := loc (⟨o, by omega⟩ : Fin L) q
    let Y₀ := loc (⟨0, by omega⟩ : Fin L) q
    hn Y = hn Y₀ ∧ hn (T Y - c • Y) ≤ (4 / s : ℝ) * hn Y₀ := by
  intro T Y Y₀
  have h0 : T Y₀ = c • Y₀ := by unfold T Y₀; rw [first_site, he, loc_smul]
  have hz : hn (T Y₀ - c • Y₀) = 0 := by rw [h0, sub_self]; simp [hn]
  interval_cases o
  · exact ⟨rfl, hz.le.trans (mul_nonneg (by positivity) (hn_nonneg _))⟩
  · have hL' : 0 + 2 ≤ L := by omega
    let H := padL d b L 0 2 (bond odd).h
    have h : Y = H * Y₀ * H := (placed_moves hq hL' b).symm
    obtain ⟨hh, hu⟩ := placed_unitary odd hL' b
    have hnH : hn (H * Y₀) = hn Y₀ := by simpa only [hh] using hn_mul_unitary_left (N := Y₀) hu
    rw [h, hn_mul_unitary_right hu, hnH]
    refine ⟨rfl, (row_mul_error (odd := odd) hL' hs b (H * Y₀) c).1.trans ?_⟩
    rw [hnH]
    refine (add_le_add le_rfl (row_mul_error (odd := odd) hL' hs b Y₀ c).2).trans ?_
    rw [hz]; exact le_of_eq (by ring)

lemma row_current_error (hq : Block odd q) (hs : 1 ≤ s) {c : ℂ} (he : siteMap (gate odd s s) q = c • q)
    {o : ℕ} (hL : o + 2 ≤ L) (ho : o ≤ 1) (b : ℤ) :
    let T := (gate odd s s).TcU (r := L)
    let J := padL d b L o 2 ((bond odd).jcur2 q)
    hn (T J - c • J) ≤ (12 / s : ℝ) * hn (loc (⟨0, by omega⟩ : Fin L) q) := by
  intro T J
  let H := padL d b L o 2 (bond odd).h
  let Y := loc (⟨o, by omega⟩ : Fin L) q
  have e : T J - c • J =
      Complex.I • ((T (Y * H) - c • (Y * H)) - (T (H * Y) - c • (H * Y))) := by
    rw [show J = Complex.I • (Y * H - H * Y) from placed_current hq hL b]
    change (gate odd s s).TcUL _ - _ = _
    rw [map_smul, map_sub, smul_comm c Complex.I, smul_sub c]
    change Complex.I • (T (Y * H) - T (H * Y)) - _ = _
    simp only [smul_sub]
    abel
  rw [e, hn_smul, Complex.norm_I, one_mul]
  obtain ⟨h1, h2⟩ := row_mul_error (odd := odd) hL hs b Y c
  obtain ⟨h3, h4⟩ := row_site_error hq hs he hL ho b
  refine (hn_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [h3]
  refine (add_le_add (add_le_add le_rfl h4) (add_le_add le_rfl h4)).trans ?_
  exact le_of_eq (by ring)

end Kpz.Graded
