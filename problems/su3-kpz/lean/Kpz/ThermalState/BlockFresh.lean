import Kpz.ThermalState.BlockFinite
import Kpz.ThermalState.BlockDiscount

/-!
# Exponential decay from tests on fresh spins

An arbitrary group of intervening blocks may increase a functional
by a fixed factor D. If k successive maximally mixed spins reduce it
by at least a factor 2D, each disjoint run pays for the entire
preceding gap. The finite renewal expansion then gives exponential
decay in a free Gibbs interval.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Segment
variable (η : Bond d) (β : ℝ) {D M : ℝ} {k : ℕ}

theorem prefix_discount (G : Segment d → ℝ)
    (hD : 1 ≤ D) (hk : 1 ≤ k) (hM : 0 < M)
    (hb : ∀ Q, G Q ≤ M) (hg : ∀ P Q : Segment d, G (P.join Q) ≤ D * G Q)
    (hs : ∀ Q, G ((mixed k).join Q) ≤ 1/(2*D) * G Q)
    (js : List ℕ) (P : Segment d) {p : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    G (P.join ((mixed (k-p)).join (chain η β js))) ≤ D * M * (1/2)^(hits k p js) := by
  have hd := zero_lt_one.trans_le hD
  induction js generalizing p P with
  | nil =>
    rw [hits, pow_zero, mul_one]
    exact (hb _).trans (le_mul_of_one_le_left hM.le hD)
  | cons j js ih =>
    rw [chain, hits]
    by_cases hj : j = 0
    · subst j
      rw [interval_zero, ← join_assoc (mixed (k-p)), join_mixed]
      by_cases h : p = 1
      · subst p
        rw [show k-1+1 = k by omega, show hit 1 0 = 1 by rfl,
          show remaining k 1 0 = k by simp [remaining], pow_add, pow_one]
        have hi := ih (mixed 0) hk le_rfl
        rw [Nat.sub_self, empty_join, empty_join] at hi
        calc
          _ ≤ D * G ((mixed k).join (chain η β js)) := hg _ _
          _ ≤ D * (1/(2*D) * G (chain η β js)) :=
            mul_le_mul_of_nonneg_left (hs _) hd.le
          _ = 1/2 * G (chain η β js) := by field_simp
          _ ≤ 1/2 * (D * M * (1/2)^(hits k k js)) :=
            mul_le_mul_of_nonneg_left hi (by norm_num)
          _ = _ := by ring
      · rw [show k-p+1 = k-(p-1) by omega]
        simp only [hit, remaining, h, ne_eq, not_false_eq_true, and_self, ite_true,
          and_false, ite_false, zero_add]
        exact ih P (by omega) (by omega)
    · simp only [hit, remaining, hj, false_and, ite_false, zero_add]
      have hi := ih ((P.join (mixed (k-p))).join (interval η β j)) hk le_rfl
      rw [Nat.sub_self, empty_join, join_assoc, join_assoc] at hi
      exact hi

theorem chain_discount (G : Segment d → ℝ)
    (hD : 1 ≤ D) (hk : 1 ≤ k) (hM : 0 < M)
    (hb : ∀ Q, G Q ≤ M) (hg : ∀ P Q : Segment d, G (P.join Q) ≤ D * G Q)
    (hs : ∀ Q, G ((mixed k).join Q) ≤ 1/(2*D) * G Q) (js : List ℕ) :
    G (chain η β js) ≤ D * M * (1/2)^(hits k k js) := by
  simpa only [Nat.sub_self, empty_join] using
    prefix_discount η β G hD hk hM hb hg hs js (mixed 0) hk le_rfl

/-- Exponential decay on a free Gibbs state from the bounded effect
of any prefix and uniform contraction on a fixed fresh prefix. -/
theorem fresh_decay (F : ∀ n : ℕ, Obs d n →ₗ[ℝ] ℝ)
    (hD : 1 ≤ D) (hk : 1 ≤ k) (hM : 0 < M)
    (hb : ∀ n (P : Obs d n), 0 ≤ P → ntr P = 1 → 0 ≤ F n P ∧ F n P ≤ M)
    (hg : ∀ n m (P : Obs d n) (Q : Obs d m), 0 ≤ P → ntr P = 1 →
      0 ≤ Q → ntr Q = 1 → F (n+m) (tensor P Q) ≤ D * F m Q)
    (hs : ∀ m (Q : Obs d m), 0 ≤ Q → ntr Q = 1 →
      F (k+m) (tensor (1 : Obs d k) Q) ≤ 1/(2*D) * F m Q) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ n, F n (freeState η β n) ≤ K * Real.exp (-c * n) := by
  obtain ⟨S⟩ := scale_exists η β
  let L := law η β S
  obtain ⟨c,K,hc,hK,h⟩ := L.conditioned_discount (a := 1/2) (by norm_num) (by norm_num) hk
  let G (P : Segment d) := F P.len P.mat
  have he := chain_discount η β G hD hk hM (fun Q => (hb _ _ Q.nonneg Q.normalized).2)
    (fun P Q => hg _ _ _ _ P.nonneg P.normalized Q.nonneg Q.normalized)
    (fun Q => hs _ _ Q.nonneg Q.normalized)
  have hm := mul_pos (zero_lt_one.trans_le hD) hM
  refine ⟨c,D*M*K,hc,mul_pos hm hK,fun n => ?_⟩
  rw [free_pieces_apply η β S]
  calc
    _ ≤ ∑ js ∈ pieces n, L.conditioned n js * (D*M*(1/2)^(hits k k js)) :=
      sum_le_sum fun js _ => mul_le_mul_of_nonneg_left (he js) (L.conditioned_pos _ _).le
    _ = D*M * ∑ js ∈ pieces n, L.conditioned n js * (1/2)^(hits k k js) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [mul_assoc (D*M)]
      exact mul_le_mul_of_nonneg_left (h n) hm.le

end Kpz.ThermalState.Block
