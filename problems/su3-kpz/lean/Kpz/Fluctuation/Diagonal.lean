import Kpz.Fluctuation.Lift

/-!
# Diagonal limits of fluctuating observables

A sufficiently slowly growing index lets us take the limit over
the system size and an approximation parameter simultaneously.
In particular every vector of the completed space has a strongly
convergent representative.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

lemma slow_index {P : ℕ → ℕ → Prop} (h : ∀ m, ∀ᶠ N in atTop, P m N) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ N in atTop, P (j N) N := by
  choose k hk using fun m => eventually_atTop.mp (h m)
  let j (N : ℕ) := Nat.findGreatest (fun m => k m ≤ N) N
  refine ⟨j,tendsto_atTop.2 fun m => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (k m)] with N hn hN
    exact Nat.le_findGreatest (P:=fun m => k m ≤ N) hn hN
  · filter_upwards [eventually_ge_atTop (k 0)] with N hn
    exact hk _ _ (Nat.findGreatest_spec (P:=fun m => k m ≤ N) (Nat.zero_le N) hn)

lemma continuous_of_diagonal {E : Type*} [MetricSpace E] {f : E → ℝ}
    {a : E} (F : ℕ → E → ℝ) (h : ∀ s, Tendsto (fun N => F N s) atTop (𝓝 (f s)))
    (ha : ∀ s : ℕ → E, Tendsto s atTop (𝓝 a) → Tendsto (fun N => F N (s N)) atTop (𝓝 (f a))) :
    ContinuousAt f a := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_contra! hbad
  choose s hs hb using fun n : ℕ => hbad (1 / ((n:ℝ)+1)) (by positivity)
  have ht : Tendsto s atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hs n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨j,hj,he⟩ := slow_index (fun m =>
    Metric.tendsto_nhds.mp (h (s m)) (ε/2) (half_pos hε))
  obtain ⟨N,hn,hN⟩ := (he.and (Metric.tendsto_nhds.mp
    (ha (s ∘ j) (ht.comp hj)) _ (half_pos hε))).exists
  exact (hb (j N)).not_gt ((dist_triangle _ (F N (s (j N))) _).trans_lt
    ((add_lt_add (by rw [dist_comm];exact hn) hN).trans_eq (add_halves _)))

lemma sequence_approximation (x : Space d) :
    ∃ X : ℕ → ℕ → Hs d, ∃ hX : ∀ i, Strong (X i),
      Tendsto (fun i => (hX i).vec) atTop (𝓝 x) := by
  choose y hy using fun i : ℕ => (stream_dense d).exists_dist_lt x
    (show (0:ℝ) < 1/(i+1:ℝ) by positivity)
  refine ⟨fun i => (y i).val,fun i => (y i).property,?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm _ _).trans_le (hy n).le) tendsto_one_div_add_atTop_nhds_zero_nat)

theorem representative (x : Space d) : ∃ X : ℕ → Hs d, ∃ hx : Strong X, hx.vec = x := by
  obtain ⟨Y,hy,hx⟩ := sequence_approximation x
  have h (m : ℕ) : ∀ᶠ N in atTop, ∀ i ≤ m,
      ‖Y m N - Y i N‖ < ‖(hy m).vec - (hy i).vec‖ + 1/(m+1:ℝ) := by
    simp only [← Finset.mem_Iic,Filter.eventually_all_finset]
    exact fun i _ => ((hy m).vec_distance (hy i)).eventually (gt_mem_nhds
      (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨j,hj,he⟩ := slow_index h
  let X := fun N => Y (j N) N
  have ha (i : ℕ) {ε : ℝ} (hε : ‖x - (hy i).vec‖ < ε) :
      ∀ᶠ N in atTop, ‖X N-Y i N‖ < ε := by
    have hu := (((hx.comp hj).sub_const (hy i).vec).norm).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hj)
    rw [add_zero] at hu
    filter_upwards [he,hj.eventually (eventually_ge_atTop i),
      hu.eventually (gt_mem_nhds hε)] with N hN hi hN'
    exact (hN i hi).trans hN'
  have hb : Strong X := by
    apply Strong.close
    intro ε hε
    obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hx ε hε).exists
    rw [dist_comm,dist_eq_norm] at hi
    exact ⟨_,hy i,ha i hi⟩
  refine ⟨X,hb,?_⟩
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hx _ (half_pos hε)).exists
  have hc := le_of_tendsto (hb.vec_distance (hy i))
    ((ha i (by rw [← dist_eq_norm,dist_comm];exact hi : ‖x - (hy i).vec‖ < ε/2)).mono
      fun _ hn => hn.le)
  rw [← dist_eq_norm] at hc
  rw [zero_add,← add_halves ε]
  exact (dist_triangle _ (hy i).vec _).trans_lt (add_lt_add_of_le_of_lt hc hi)

end Kpz.Fluctuation
