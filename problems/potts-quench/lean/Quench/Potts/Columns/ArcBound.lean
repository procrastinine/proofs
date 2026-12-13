module

public import Quench.Potts.Columns.ArcReading

/-!
# Size-independent bounds for summable spatial fields and local detectors
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

open Kubo Protocol
open scoped Matrix.Norms.Operator
variable {s r F M ε : ℝ} {u g h : ℤ → C → ℝ} {v : ℤ → ℝ}

omit [Fintype C] [DecidableEq C] in
theorem sample_sum (hv : Summable v) (h : ∀ j, 0 ≤ v j) (n : ℕ) :
    ∑ i : Fin n, v (signedIndex i) ≤ ∑' j, v j := by
  simpa only [sum_image (signedIndex_injective n).injOn] using
    hv.sum_le_tsum (univ.image (signedIndex (n := n))) (fun j _ => h j)

omit [Fintype C] [DecidableEq C] in
theorem sample_field (hv : Summable v) (h : ∀ j, 0 ≤ v j)
    (hg : ∀ j i, |g j i| ≤ v j) (x : X) : |source (cutField g n) x| ≤ ∑' j, v j :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hg (signedIndex i) (x i))).trans
    (sample_sum hv h n))

omit [DecidableEq C] in
theorem supported_product (hu : Supported (fun _ => 1) u k) :
    ∃ F : ℝ, 0 < F ∧ ∀ n, ∀ x : Fin n → C, |∏ i, cutField u n i (x i)| ≤ F := by
  let v (j : ℤ) := ∑ i, |u j i-1|
  have hh (j : ℤ) : 0 ≤ v j := sum_nonneg (fun _ _ => abs_nonneg _)
  have hv : Summable v := by
    refine summable_of_ne_finset_zero (s := Icc (-(k:ℤ)) (k:ℤ)) fun j hj => ?_
    rw [mem_Icc] at hj
    simp [v,hu j (by omega)]
  refine ⟨Real.exp (∑' j, v j),Real.exp_pos _,fun n x => ?_⟩
  rw [Finset.abs_prod]
  refine le_trans ?_ (Real.exp_le_exp.mpr (sample_sum hv hh n))
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  have h₁ : |u (signedIndex i) (x i) - 1| ≤ v (signedIndex i) :=
    single_le_sum (f := fun a => |u (signedIndex i) a-1|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have h₂ := abs_sub_abs_le_abs_sub (u (signedIndex i) (x i)) 1
  rw [abs_one] at h₂
  unfold cutField
  linarith [Real.add_one_le_exp (v (signedIndex i))]

theorem local_detector (hu : Supported (fun _ => 1) u k) :
    ∃ F : ℝ, 0 < F ∧ ∀ n,
      TraceBound (toEuclideanLin (detector (cutField u n))) 0 F := by
  obtain ⟨F,hF,h⟩ := supported_product hu
  exact ⟨F,hF,fun n => detector_factor hF (h n)⟩

omit [Fintype C] [DecidableEq C] in
theorem truncate (hv : Summable v) (h : ∀ j, 0 ≤ v j)
    (hg : ∀ j i, |g j i| ≤ v j) (hε : 0 < ε) :
    ∃ g' : ℤ → C → ℝ, ∃ k, Supported (fun _ => 0) g' k ∧
      (∀ j i, |g' j i| ≤ v j) ∧
      ∀ n, ∀ x : Fin n → C, |source (cutField g n) x-source (cutField g' n) x| ≤ ε := by
  obtain ⟨s,hs⟩ := (hv.hasSum.eventually
    (lt_mem_nhds (show (∑' j, v j)-ε < ∑' j, v j by linarith))).exists
  let g' (j : ℤ) := if j ∈ s then g j else fun _ => 0
  let w (j : ℤ) := v j - (s: Set ℤ).indicator v j
  have hw : Summable w := hv.sub (hv.indicator _)
  have hw₀ (j : ℤ) : 0 ≤ w j := by
    by_cases hj : j ∈ s <;> simp [w,hj,h]
  have ht : ∑' j, w j ≤ ε := by
    unfold w
    rw [hv.tsum_sub (hv.indicator (s:Set ℤ)),
      tsum_eq_sum (s := s) (fun j hj => Set.indicator_of_notMem (show j ∉ (s : Set ℤ) from hj) v)]
    rw [sum_congr rfl (fun j hj => Set.indicator_of_mem (show j ∈ (s : Set ℤ) from hj) v)]
    linarith
  refine ⟨g',s.sup Int.natAbs,?_,?_,?_⟩
  · intro j hj
    exact ite_eq_right (show j ∉ s from fun hh => hj.not_ge (le_sup (f := Int.natAbs) hh))
  · intro j i
    by_cases hj : j ∈ s <;> simp [g',hj,hg,h]
  intro n x
  rw [source,source,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans ((sample_sum hw hw₀ n).trans ht))
  intro i _
  by_cases hi : signedIndex i ∈ s <;> simp [cutField,g',w,hi,hg]

end Quench.Potts.Spatial.Arcs
end
