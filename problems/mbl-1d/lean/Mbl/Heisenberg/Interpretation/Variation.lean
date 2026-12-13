module

public import Mbl.Heisenberg.Interpretation.TailLaw

/-!
# Convergence in total variation on the count space

The limiting tail has no mass at infinity. Pointwise convergence of
the tails therefore gives convergence of probabilities uniformly over
all subsets of the nonnegative integers.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace Wall.Tail

variable {f g : ℝ → ℝ}

lemma finite_mass (h : Tail f) (s : Finset ℕ) :
    h.law.real (↑s : Set ℕ) = ∑ i ∈ s, jump f i := by
  have hd : (↑s : Set ℕ).PairwiseDisjoint (fun i => ({i} : Set ℕ)) :=
    fun _ _ _ _ hne => by simpa
  have he : (↑s : Set ℕ) = ⋃ i ∈ s, ({i} : Set ℕ) := by ext; simp
  rw [he,measureReal_biUnion_finset hd (fun i _ => measurableSet_singleton i)]
  exact sum_congr rfl fun i _ => h.atom i

lemma partial_mass (h : Tail f) (A : Set ℕ) (N : ℕ) :
    h.law.real A = (∑ i ∈ range N, A.indicator (jump f) i) +
      h.law.real (A \ ↑(range N)) := by
  classical
  have he : A ∩ ↑(range N) = ↑((range N).filter (· ∈ A)) := by
    ext i
    simp [and_comm]
  have hm := measureReal_inter_add_sdiff (μ := h.law) (s := A) (range N).measurableSet
  rw [he,h.finite_mass,sum_filter] at hm
  simpa only [Set.indicator] using hm.symm

lemma tail_le (h : Tail f) (A : Set ℕ) (N : ℕ) :
    h.law.real (A \ ↑(range N)) ≤ f N := by
  rw [h.nat_tail]
  exact measureReal_mono fun _ hi => le_of_not_gt (mt mem_range.mpr hi.2)

lemma difference (h : Tail f) (h' : Tail g) (A : Set ℕ) (N : ℕ) :
    |h.law.real A - h'.law.real A| ≤
      (∑ i ∈ range N, |jump f i - jump g i|) + (f N + g N) := by
  rw [h.partial_mass A N,h'.partial_mass A N,add_sub_add_comm,← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) ?_)
  · refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ A
    · simp only [Set.indicator_of_mem hi,le_refl]
    · simp only [Set.indicator_of_notMem hi,sub_zero,abs_zero,abs_nonneg]
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg measureReal_nonneg,abs_of_nonneg measureReal_nonneg]
    exact add_le_add (h.tail_le A N) (h'.tail_le A N)

lemma convergence (h : Tail f) {ι : Type*} {F : ι → ℝ → ℝ} {l : Filter ι}
    (hf : ∀ i, Tail (F i)) (ht : ∀ a : ℝ, Tendsto (fun i => F i a) l (𝓝 (f a))) :
    TendstoUniformly (fun i => (hf i).law.real) h.law.real l := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := (h.vanishes.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  have hm (n : ℕ) : Tendsto (fun i => |jump f n - jump (F i) n|) l (𝓝 0) := by
    have he : Tendsto (fun i => jump (F i) n) l (𝓝 (jump f n)) :=
      (ht n).sub (ht (↑(n+1:ℕ)))
    simpa only [sub_self,abs_zero] using (tendsto_const_nhds (x := jump f n) |>.sub he).abs
  have hs : Tendsto (fun i => ∑ n ∈ range N, |jump f n - jump (F i) n|) l (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range N) (fun n _ => hm n)
  have he := hs.add ((tendsto_const_nhds (x := f N)).add (ht N))
  filter_upwards [he.eventually (gt_mem_nhds (show 0+(f N+f N) < ε by linarith))]
    with i hi A
  rw [Real.dist_eq]
  exact (h.difference (hf i) A N).trans_lt hi

end Wall.Tail

end Mbl.Heisenberg
