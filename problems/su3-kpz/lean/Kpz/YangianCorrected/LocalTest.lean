import Kpz.YangianCorrected.WindowScale
import Kpz.YangianCorrected.RegisterSplit

/-!
# A uniform local test for a collection of intervals

Any number of disjoint or overlapping corrections may be active.
Only the connected tests for at most three corrections and bounds
on short windows are required.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

def active (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) :=
  t.filter fun i => m ≤ F.lo i ∧ F.hi i ≤ n

structure Tested (F : Family ι (Mat α)) (t : Finset ι) (r : ℕ) : Prop where
  width : ∀ i ∈ t, F.hi i - F.lo i ≤ r
  hermitian : F.Hermitian
  samples : ∀ m n, m ≤ n → n-m ≤ 3*(r-1)+1 →
    ∀ u ⊆ t, (∀ i ∈ u, m ≤ F.lo i ∧ F.hi i ≤ n) → u.card ≤ 3 →
    (∀ k, m < k → k < n → ∃ i ∈ u, F.lo i < k ∧ k < F.hi i) →
    ∀ c : ι → ℝ, (∀ i ∈ u, Sample (c i)) → F.test m n u c

lemma inside_active (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) :
    F.encoded.Inside m n (F.active t m n) :=
  fun _ hi => (mem_filter.mp hi).2

theorem Tested.all (h : F.Tested t r) (hm : m ≤ n) {u : Finset ι} (hu : u ⊆ t)
    (hs : F.encoded.Inside m n u) (c : ι → ℝ) : F.test m n u c :=
  F.finite_test hm hs (fun i hi => h.width i (hu hi))
    (fun a b _ hab _ hl v hv => h.samples a b hab hl v (hv.trans hu)) c

def stepSeries (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) :=
  F.encoded.passage m n (F.active t m n)

theorem Tested.solution (h : F.Tested t r) (hm : m ≤ n) (c : ι → ℂ) :
    Fundamental.Solution (total F.encoded.site m n)
      (F.encoded.parameter m n (F.active t m n) c) (F.stepSeries t m n c) := by
  have hs := F.inside_active t m n
  exact passage_solution h.hermitian hm hs (h.all hm (filter_subset ..) hs) c

theorem Tested.compact (h : F.Tested t r) (m n : ℕ) :
    Fundamental.Compact (total F.encoded.site m n)
      (F.encoded.parameter m n (F.active t m n) (fun _ => 1)) := by
  have he : F.encoded.parameter m n (F.active t m n) (fun _ => 1) =
      -(F.encoded.vary (fun _ => (1:ℝ))).charge m n (F.active t m n) := by
    simp only [Chain.parameter,Chain.charge,Chain.vary,one_smul]
  rw [he]
  exact (h.hermitian.compact _).charge m n _

variable [DecidableEq ι]
theorem Tested.cut (h : F.Tested t r) (hm : m ≤ k) (hn : k ≤ n)
    (hs : 0 < s) {c : ι → ℂ} (hz : ∀ i ∈ t, F.lo i < k → k < F.hi i → c i = 0) :
    Symmetric.formal (F.stepSeries t m n c) s =
      Symmetric.formal (F.stepSeries t k n c) s * Symmetric.formal (F.stepSeries t m k c) s := by
  let u := F.active t m k ∪ F.active t k n
  have hsub : u ⊆ F.active t m n := by
    intro i hi
    simp only [u,active,mem_union,mem_filter] at hi ⊢
    rcases hi with h|h <;> exact ⟨h.1,by omega⟩
  have hi : F.encoded.Inside m n u := fun i hi => F.inside_active t m n i (hsub hi)
  have hh := h.all (hm.trans hn) (hsub.trans (filter_subset ..)) hi
  have he : F.stepSeries t m n c = F.encoded.passage m n u c := by
    refine F.encoded.passage_trim m n hsub ?_
    intro i hi hu
    simp only [u,active,mem_filter,mem_union,not_or] at hi hu
    apply hz i hi.1
    · by_contra! hk
      exact hu.2 ⟨hi.1,hk,hi.2.2⟩
    · by_contra! hk
      exact hu.1 ⟨hi.1,hi.2.1,hk⟩
  rw [he]
  exact Symmetric.split F.encoded hm hn (F.inside_active t m k) (F.inside_active t k n)
    (passage_solution h.hermitian (hm.trans hn) hi hh c) (h.solution hm c) (h.solution hn c) hs

end Cartesian.Family
end Kpz.Yangian.Corrected
