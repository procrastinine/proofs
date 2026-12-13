module

public import Quench.Potts.Columns.Symmetry

/-!
# Comparing two finite rings at the same temperature

A single column transfer governs both sizes at each mesh refinement.
The bulk projections cancel on subtraction, so one can pass to the
quantum matrices with an error bound expressed entirely in terms of
finite-ring partition sums.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Spatial

open Matrix Filter Topology

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {t u F G : ℝ} {f g : C → ℝ} {n j N M : ℕ}

/-- A normalized heat pair. Only the values at circumferences N > j
are used in infinite-volume limits. -/
def read (e t u : ℝ) (f g : C → ℝ) (j N : ℕ) :=
  if hj : j < N then
    letI : NeZero N := ⟨(Nat.zero_le j |>.trans_lt hj).ne'⟩
    marked e t u f g (⟨j,hj⟩ : Fin N) / ring C e (t+u) N
  else 0

omit [Nonempty C] in
theorem read_eq [NeZero N] (e t u : ℝ) (f g : C → ℝ) (j : Fin N) :
    read e t u f g j.val N = marked e t u f g j / ring C e (t+u) N := by
  rw [read, dite_eq_left j.isLt]

abbrev first (f : C → ℝ) (k : ℕ) (a : Fin (width k) → C) := f (a 0)
abbrev second (g : C → ℝ) (k : ℕ) (a : Fin (width k) → C) := g (a (cut k))

theorem read_limit (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (f g : C → ℝ) (hj : j < N) :
    Tendsto (fun k => Heat.pair (transfer C e t u k) (first f k) (second g k) j (N-j))
      atTop (𝓝 (read e t u f g j N)) := by
  let : NeZero N := ⟨(Nat.zero_le _ |>.trans_lt hj).ne'⟩
  have h := correlation_limit ht hu e f g (⟨j,hj⟩ : Fin N)
  rw [read, dite_eq_left hj]
  simp only [Heat.pair, Nat.add_sub_of_le hj.le]
  exact h

omit [Nonempty C] in
theorem mesh_error (e t u : ℝ) (k : ℕ) (P : Heat.Peak (transfer C e t u k))
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ c, |f c| ≤ F) (hg : ∀ c, |g c| ≤ G)
    (hn : 0 < n) (j : ℕ) {l : ℕ} (hl : n ≤ l) :
    |Heat.pair (transfer C e t u k) (first f k) (second g k) j l -
      P.bulk (first f k) (second g k) j| ≤
      2 * Heat.traceRatio (transfer C e t u k) n ^ (l/n) * (F*G) := by
  refine (P.finite_error j l hF hG (fun a => hf _) (fun a => hg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (P.excess_bound (P.excess_le_ratio n) hn hl) (by norm_num)) (mul_nonneg hF hG)

theorem read_compare (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ c, |f c| ≤ F) (hg : ∀ c, |g c| ≤ G)
    (hn : 0 < n) (hN : j+n ≤ N) (hM : j+n ≤ M) :
    |read e t u f g j N - read e t u f g j M| ≤
      2 * ratio C e (t+u) n ^ ((N-j)/n) * (F*G) +
      2 * ratio C e (t+u) n ^ ((M-j)/n) * (F*G) := by
  have hr := ratio_limit C ht hu e hn
  have h₁ := read_limit ht hu e f g (show j < N by omega)
  have h₂ := read_limit ht hu e f g (show j < M by omega)
  refine le_of_tendsto_of_tendsto' (h₁.sub h₂).abs
    ((((hr.pow _).const_mul _).mul_const _).add (((hr.pow _).const_mul _).mul_const _))
    (fun k => ?_)
  obtain ⟨P⟩ := peak C ht hu e k
  refine (abs_sub_le _ (P.bulk (first f k) (second g k) j) _).trans (add_le_add ?_ ?_)
  · exact mesh_error e _ _ k P hF hG hf hg hn j (by omega)
  rw [abs_sub_comm]
  exact mesh_error e _ _ k P hF hG hf hg hn j (by omega)

theorem read_decay (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ c, |f c| ≤ F) (hg : ∀ c, |g c| ≤ G)
    (hc : ∑ c, f c = 0) (hn : 0 < n) (hs : ratio C e (t+u) n < 1) (hN : j+n ≤ N) :
    |read e t u f g j N| ≤
      2 * ratio C e (t+u) n ^ ((N-j)/n) * (F*G) +
      ratio C e (t+u) n ^ (j/n) * (F*G) := by
  have hr := ratio_limit C ht hu e hn
  have h₁ := read_limit ht hu e f g (show j < N by omega)
  refine le_of_tendsto_of_tendsto h₁.abs
    ((((hr.pow _).const_mul _).mul_const _).add ((hr.pow _).mul_const _)) ?_
  filter_upwards [hr.eventually (gt_mem_nhds hs)] with k hk
  obtain ⟨P⟩ := peak C ht hu e k
  let B := P.bulk (first f k) (second g k) j
  have h := mesh_error e _ _ k P hF hG hf hg hn j (show n ≤ N-j by omega)
  have hv : |B| ≤ Heat.traceRatio (transfer C e t u k) n ^ (j/n) * (F*G) :=
    P.bulk_decay hn (P.excess_le_ratio n) hk hF hG
      (fun a => hf (a 0)) (fun a => hg (a (cut k))) (centred e t u k hc 0)
  exact le_trans (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)) (add_le_add le_rfl hv)

end Quench.Potts.Spatial
