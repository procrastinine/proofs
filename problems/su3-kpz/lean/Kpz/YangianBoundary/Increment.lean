import Kpz.YangianBoundary.Packing

/-!
# The isolated-register limit

For each fixed magnetic field, rapidity, and finite set of flows
there is an infinite-volume cost of inserting one more register.
The bound is uniform over all tails with a common spacing bound.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Plan

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ u : ℝ)

def extra (l : List ℝ) (x : Flows) :=
  (cell Q v μ (u::l)).value x - (cell Q v μ l).value x

lemma extra_perm {l k : List ℝ} (h : l.Perm k) (x : Flows) :
    extra Q v μ u l x = extra Q v μ u k x := by
  rw [extra,extra,value_perm Q v μ (h.cons u),value_perm Q v μ h]

def isolated (n : ℕ) := extra Q v μ u (List.replicate n 0)

theorem clean (x : Flows) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ n t : ℕ, k ≤ n → k ≤ t → ∀ l : List ℝ,
      Spacing (payload (List.replicate n 0 ++ l)) (m+1) →
      TwoValues (payload (List.replicate n 0 ++ l)) u →
      |extra Q v μ u (List.replicate n 0 ++ l) x - isolated Q v μ u t x| < ε := by
  obtain ⟨C,ρ,_,hp,hr,h⟩ := stable Q v μ u x (m+1)
  have hz : Tendsto (fun n : ℕ => C*ρ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_mul C
  obtain ⟨r,hr'⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  refine ⟨2*r,?_⟩
  intro n t hn ht l hs hu
  let L := n+l.length+t+2
  have : NeZero L := ⟨by unfold L; omega⟩
  have he : ∀ i, i < 2*r → payload (List.replicate n 0 ++ l) i =
      payload (List.replicate t 0) i := by
    simpa only [List.append_nil] using payload_agree l [] hn ht
  have hv : TwoValues (payload (List.replicate t 0)) u :=
    payload_values fun _ h => Or.inl (List.mem_replicate.mp h).2
  have h' := h (L := L) hs (Packed.pure m t).spacing hu hv r he
  rw [insertion_value Q v μ u (l := List.replicate n 0 ++ l)
      (by simp; unfold L; omega : 2 + _ ≤ L),
    insertion_value Q v μ u (l := List.replicate t 0)
      (by simp; unfold L; omega : 2 + _ ≤ L)] at h'
  exact h'.trans_lt hr'

theorem isolated_exists (x : Flows) :
    ∃ f : ℝ, Tendsto (fun n => isolated Q v μ u n x) atTop (𝓝 f) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := clean Q v μ u x 0 ε hε
  refine ⟨k,?_⟩
  intro n hn t ht
  have h := hk n t hn ht []
  rw [List.append_nil] at h
  rw [Real.dist_eq]
  exact h (Packed.pure 0 n).spacing
    (payload_values fun _ hm => Or.inl (List.mem_replicate.mp hm).2)

def excess (x : Flows) := Classical.choose (isolated_exists Q v μ u x)

theorem isolated_limit (x : Flows) :
    Tendsto (fun n => isolated Q v μ u n x) atTop (𝓝 (excess Q v μ u x)) :=
  Classical.choose_spec (isolated_exists Q v μ u x)

theorem uniform (x : Flows) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : List ℝ,
      Spacing (payload (List.replicate n 0 ++ l)) (m+1) →
      TwoValues (payload (List.replicate n 0 ++ l)) u →
      |extra Q v μ u (List.replicate n 0 ++ l) x - excess Q v μ u x| ≤ ε := by
  obtain ⟨k,hk⟩ := clean Q v μ u x m ε hε
  filter_upwards [eventually_ge_atTop k] with n hn l hs hu
  exact le_of_tendsto ((tendsto_const_nhds.sub (isolated_limit Q v μ u x)).abs)
    ((eventually_ge_atTop k).mono fun t ht => (hk n t hn ht l hs hu).le)

end Kpz.Yangian.BoundaryRow
