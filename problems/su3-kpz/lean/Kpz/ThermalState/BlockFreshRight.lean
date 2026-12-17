import Kpz.ThermalState.BlockFresh

/-!
# Fresh spins at the right end

The law of the list of block lengths is invariant under reversal.
Applying the same contraction argument from the opposite end does
not require the individual block states or the Hamiltonian to have
reflection symmetry.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Segment

theorem span_reverse (js : List ℕ) : span js.reverse 0 = span js 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.reverse_cons, span_append, span_eq, ih, span, span, span]
    omega

theorem Law.product_reverse (L : Law) (js : List ℕ) : L.product js.reverse = L.product js := by
  simp [Law.product, List.map_reverse, List.prod_reverse]

theorem sum_reverse_pieces (f : List ℕ → ℝ) (n : ℕ) :
    ∑ js ∈ pieces n, f js.reverse = ∑ js ∈ pieces n, f js := by
  refine sum_bij (fun js _ => js.reverse) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro js h
    simpa only [mem_pieces, span_reverse] using h
  · intro js _ ks _ h
    simpa using congrArg List.reverse h
  · intro js h
    exact ⟨js.reverse, by simpa only [mem_pieces, span_reverse] using h, List.reverse_reverse _⟩

variable (η : Bond d) (β : ℝ) {D M : ℝ} {k : ℕ}

theorem chain_append (js ks : List ℕ) :
    chain η β (js++ks) = (chain η β js).join (chain η β ks) := by
  induction js with
  | nil => simp [chain]
  | cons j js ih => rw [List.cons_append, chain, ih, chain, join_assoc]

theorem suffix_discount (G : Segment d → ℝ)
    (hD : 1 ≤ D) (hk : 1 ≤ k) (hM : 0 < M)
    (hb : ∀ Q, G Q ≤ M) (hg : ∀ P Q : Segment d, G (P.join Q) ≤ D * G P)
    (hs : ∀ Q : Segment d, G (Q.join (mixed k)) ≤ 1/(2*D) * G Q)
    (js : List ℕ) (P : Segment d) {p : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    G ((chain η β js.reverse).join ((mixed (k-p)).join P)) ≤
      D * M * (1/2)^(hits k p js) := by
  have hd := zero_lt_one.trans_le hD
  induction js generalizing p P with
  | nil =>
    rw [hits, pow_zero, mul_one]
    exact (hb _).trans (le_mul_of_one_le_left hM.le hD)
  | cons j js ih =>
    rw [List.reverse_cons, chain_append, chain, chain, join_empty, hits, join_assoc]
    by_cases hj : j = 0
    · subst j
      rw [interval_zero, ← join_assoc (mixed 1), join_mixed]
      by_cases h : p = 1
      · subst p
        rw [show 1+(k-1) = k by omega, show hit 1 0 = 1 by rfl,
          show remaining k 1 0 = k by simp [remaining], pow_add, pow_one, ← join_assoc]
        have hi := ih (mixed 0) hk le_rfl
        rw [Nat.sub_self, empty_join, join_empty] at hi
        calc
          _ ≤ D * G ((chain η β js.reverse).join (mixed k)) := hg _ _
          _ ≤ D * (1/(2*D) * G (chain η β js.reverse)) :=
            mul_le_mul_of_nonneg_left (hs _) hd.le
          _ = 1/2 * G (chain η β js.reverse) := by field_simp
          _ ≤ 1/2 * (D * M * (1/2)^(hits k k js)) :=
            mul_le_mul_of_nonneg_left hi (by norm_num)
          _ = _ := by ring
      · rw [show 1+(k-p) = k-(p-1) by omega]
        simp only [hit, remaining, h, ne_eq, not_false_eq_true, and_self, ite_true,
          and_false, ite_false, zero_add]
        exact ih P (by omega) (by omega)
    · simp only [hit, remaining, hj, false_and, ite_false, zero_add]
      have hi := ih ((interval η β j).join ((mixed (k-p)).join P)) hk le_rfl
      rwa [Nat.sub_self, empty_join] at hi

/-- Right-end counterpart of the fresh-prefix transfer bound. -/
theorem fresh_decay_right (F : ∀ n : ℕ, Obs d n →ₗ[ℝ] ℝ)
    (hD : 1 ≤ D) (hk : 1 ≤ k) (hM : 0 < M)
    (hb : ∀ n (P : Obs d n), 0 ≤ P → ntr P = 1 → 0 ≤ F n P ∧ F n P ≤ M)
    (hg : ∀ n m (P : Obs d n) (Q : Obs d m), 0 ≤ P → ntr P = 1 →
      0 ≤ Q → ntr Q = 1 → F (n+m) (tensor P Q) ≤ D * F n P)
    (hs : ∀ m (Q : Obs d m), 0 ≤ Q → ntr Q = 1 →
      F (m+k) (tensor Q (1 : Obs d k)) ≤ 1/(2*D) * F m Q) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ n, F n (freeState η β n) ≤ K * Real.exp (-c * n) := by
  obtain ⟨S⟩ := scale_exists η β
  let L := law η β S
  obtain ⟨c,K,hc,hK,h⟩ := L.conditioned_discount (a := 1/2) (by norm_num) (by norm_num) hk
  let G (P : Segment d) := F P.len P.mat
  have he (js : List ℕ) : G (chain η β js.reverse) ≤ D * M * (1/2)^(hits k k js) := by
    have h := suffix_discount η β G hD hk hM (fun Q => (hb _ _ Q.nonneg Q.normalized).2)
      (fun P Q => hg _ _ _ _ P.nonneg P.normalized Q.nonneg Q.normalized)
      (fun Q => hs _ _ Q.nonneg Q.normalized) js (mixed 0) hk le_rfl
    rwa [Nat.sub_self, empty_join, join_empty] at h
  have hm := mul_pos (zero_lt_one.trans_le hD) hM
  refine ⟨c,D*M*K,hc,mul_pos hm hK,fun n => ?_⟩
  rw [free_pieces_apply η β S, ← sum_reverse_pieces]
  calc
    _ ≤ ∑ js ∈ pieces n, L.conditioned n js * (D*M*(1/2)^(hits k k js)) := by
      refine sum_le_sum fun js _ => ?_
      simp only [Law.conditioned, Law.product_reverse]
      exact mul_le_mul_of_nonneg_left (he js) (L.conditioned_pos _ _).le
    _ = D*M * ∑ js ∈ pieces n, L.conditioned n js * (1/2)^(hits k k js) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [mul_assoc (D*M)]
      exact mul_le_mul_of_nonneg_left (h n) hm.le

end Kpz.ThermalState.Block
