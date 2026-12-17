import Kpz.YangianRange.SeparateSpin
import Kpz.YangianRange.Combinations

/-!
# Commuting with the two-site variation of an ordered pair

The Jacobi identity gives two boundary terms. To control the one
containing an ordered pair, we use the finite range of the commutator
and its invariance on each side of an interior site.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Filter

variable {h : Obs d 2} {A : Obs d (m+1)} {v : Fin N → ℝ}

lemma interior_across {k : ℕ} {i : Fin L}
    (hi : k+m+2 ≤ i.val) (hi' : i.val+(k+m+2) < L)
    (hc : ∀ j : Fin L, k ≤ j.val → j.val+k < L → ∀ P : One d,
      Commute (adM (interval h L) (interval A L)) (loc j P)) :
    ∀ x y : Fin L, x ≤ i → i ≤ y →
      endsPart x y (adM (interval h L) (interval A L)) = 0 := by
  intro x y hx hy
  by_cases hs : x.val + (m+1) < y.val
  · exact projected_shorter h A hs
  apply endsPart_left
  exact fun a b => (hc x (by omega) (by omega) (eu a b)).eq

theorem InteriorCommutes.pair (hc : InteriorCommutes (interval A) (interval h))
    (ha : SpinInvariant V A) (hh : SpinInvariant V h)
    (ht : PairTest V (interval A) v) :
    InteriorCommutes (interval A) (interval (adM h (ordered V (V.act v) 2))) := by
  obtain ⟨k,hk⟩ := hc
  obtain ⟨p,hp⟩ := (((Represents.self ha).test_ends v).mp ht).interval_commutes h
  refine ⟨k+m+2+p,?_⟩
  filter_upwards [hk,hp] with L hL hP i hi hi' P
  have hL' (j : Fin L) (hj : k ≤ j.val) (hj' : j.val+k < L) (Y : One d) :
      Commute (adM (interval h L) (interval A L)) (loc j Y) := by
    rw [ad_skew]
    exact (hL j hj hj' Y).neg_left
  have hs : SpinInvariant V (adM (interval h L) (interval A L)) := by
    intro a
    have h₁ := interval_invariant hh L a
    have h₂ := interval_invariant ha L a
    rw [ad_apply]
    exact (h₁.mul_left h₂).sub_left (h₂.mul_left h₁)
  have hz := ordered_across hs (hL' i (by omega) (by omega))
    (interior_across (i:=i) (by omega) (by omega) hL') (act_mem V v) P
  have hq := hP i (by omega) (by omega) P
  rw [← ordered_interval h hh v]
  have he := ad_bracket (interval h L) (interval A L) (ordered V (V.act v) L)
  rw [ad_skew (interval h L) (adM (interval A L) _)] at he
  rw [show adM (interval A L) (adM (interval h L) (ordered V (V.act v) L)) =
      -adM (adM (interval A L) (ordered V (V.act v) L)) (interval h L) -
      adM (adM (interval h L) (interval A L)) (ordered V (V.act v) L) by
        rw [he]; abel]
  exact hq.neg_left.sub_left hz

end Kpz.Yangian.Range
