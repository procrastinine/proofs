import Kpz.YangianEnergy.Local

/-!
# Locality of the logarithmic derivative to every finite order

Each fresh site at which the two physical representatives agree
increases the order of contact by one. Consequently a full insertion
on a ring factors, through order n, into a density on n+2 sites
times the usual transfer matrix.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {L : ℕ} [NeZero L]

lemma segment_mono (i : Fin L) {m n : ℕ} (hm : m ≤ n) :
    segment i m ⊆ segment i n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [segment_split]
  exact List.subset_append_right _ _

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero L] [NeZero d]

lemma fresh_density (i j : Fin L) {n : ℕ} (hj : j ∉ segment i (n+2)) (u v : ℝ) :
    Q.placed j v * siteHom (Fin d) (Cfg d L) (Q.density i n u) * (Q.placed j v)ᴴ =
      siteHom (Fin d) (Cfg d L) (Q.density i n u) := by
  have hc : Commute (siteHom (Fin d) (Cfg d L) (Q.density i n u)) (Q.placed j v) :=
    commute_siteHom_thA (fun a b => ((Q.local_density i n u).away hj _).symm.eq) _
  rw [← hc.eq, mul_assoc, (Q.placed_unitary j v).2, mul_one]

theorem same_density (i : Fin L) {n : ℕ} (hn : n+2 ≤ L) :
    Same n (Q.moved i (n+1)) (fun t => siteHom (Fin d) (Cfg d L) (Q.density i n t)) := by
  induction n with
  | zero =>
    apply Same.zero
    rw [Q.moved_succ, Q.placed_zero, exchangeAt_star, Q.pure_density i hn]
  | succ n ih =>
    let j := i + ((n+2 : ℕ) : Fin L)
    have hj : j ∉ segment i (n+2) := last_fresh i (by omega)
    have hs := smooth_linear ((siteHom (Fin d) (Cfg d L)).toLinearMap.restrictScalars ℝ)
      (Q.smooth_density i n)
    have he := (ih (by omega)).freeze (Q.smooth_moved i (n+1)) hs (Q.smooth_placed j)
      (smooth_star (Q.smooth_placed j))
      (fun t => (Q.fresh_density i j hj t t).trans (Q.fresh_density i j hj t 0).symm)
    refine he.trans (Same.of_eq fun t => ?_)
    rw [Q.placed_zero, exchangeAt_star, Q.pure_density i hn]

theorem same_longer (i : Fin L) {n m : ℕ} (hm : n+1 ≤ m) (hl : m < L) :
    Same n (Q.moved i m) (fun t => siteHom (Fin d) (Cfg d L) (Q.density i n t)) := by
  induction m, hm using Nat.le_induction with
  | base => exact Q.same_density i (by omega)
  | succ m hm ih =>
    let j := i + ((m+1 : ℕ) : Fin L)
    have hj : j ∉ segment i (n+2) :=
      fun h => last_fresh i hl (segment_mono i (show n+2 ≤ m+1 by omega) h)
    have hs := smooth_linear ((siteHom (Fin d) (Cfg d L)).toLinearMap.restrictScalars ℝ)
      (Q.smooth_density i n)
    have h₁ := (ih (by omega)).left (Q.smooth_moved i m) hs (Q.smooth_placed j)
    have h₂ := h₁.right ((Q.smooth_placed j).mul (Q.smooth_moved i m)) ((Q.smooth_placed j).mul hs)
      (smooth_star (Q.smooth_placed j))
    exact h₂.trans (Same.of_eq fun t => Q.fresh_density i j hj t t)

lemma moved_insertion (i : Fin L) {m : ℕ} (hm : m < L) (u : ℝ) :
    Q.moved i m u * monodromy (fun _ => Q.R u) (segment i (m+1)) =
      monodromy (Function.update (fun _ => Q.R u) i (deriv Q.R u)) (segment i (m+1)) := by
  induction m with
  | zero =>
    rw [Q.moved_zero, segment_end, segment_zero, Nat.cast_zero, add_zero, monodromy_cons,
      monodromy_cons, Function.update_self]
    simp only [monodromy, List.map_nil, List.prod_nil, mul_one, ← map_mul, mul_assoc,
      show (Q.R u)ᴴ * Q.R u = 1 from (Q.labels.unitary u).1]
  | succ m ih =>
    let j := i + ((m+1 : ℕ) : Fin L)
    have hne : j ≠ i := by
      intro e
      have hj : j ∉ segment i (m+1) := last_fresh i hm
      rw [e, segment_start] at hj
      simp at hj
    rw [Q.moved_succ, segment_end, monodromy_cons, monodromy_cons, Function.update_of_ne hne]
    change Q.placed j u * _ * (Q.placed j u)ᴴ * (Q.placed j u * _) = Q.placed j u * _
    rw [mul_assoc, ← mul_assoc (Q.placed j u)ᴴ, (Q.placed_unitary j u).1, one_mul, mul_assoc,
      ih (by omega)]

theorem local_insertion (i : Fin L) {n : ℕ} (hn : n+2 ≤ L) :
    Same n (Q.term i) (fun t => Q.density i n t * Q.transfer L t) := by
  have hs := smooth_linear ((siteHom (Fin d) (Cfg d L)).toLinearMap.restrictScalars ℝ)
    (Q.smooth_density i n)
  have hw := smooth_monodromy (W := fun t _ => Q.R t) (segment i L) fun _ => Q.smooth_R
  have h₁ := (Q.same_longer i (m := L-1) (n := n) (by omega) (by omega)).right
    (Q.smooth_moved _ _) hs hw
  have h₂ := h₁.linear ((Q.smooth_moved i (L-1)).mul hw) (hs.mul hw) (ptrAL.restrictScalars ℝ)
  refine Same.trans (Same.of_eq ?_) (h₂.trans (Same.of_eq ?_))
  · intro t
    have e := Q.moved_insertion i (show L-1 < L by omega) t
    rw [Nat.sub_add_cancel (NeZero.pos L)] at e
    change Q.term i t = ptrA (_ * _)
    rw [e, trace_segment, term]
  · intro t
    change ptrA (siteHom (Fin d) (Cfg d L) (Q.density i n t) * _) = _
    rw [ptrA_siteHom_mul, trace_segment, transfer]

end RationalSquare

end Kpz.Yangian
