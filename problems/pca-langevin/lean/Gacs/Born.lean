import Gacs.Hybrid

/-!
# From coherent amplitudes to a joint law on recorded outcomes

The basis index includes any ancillary systems and records. No measurement is
inserted between gates. A path of nonzero matrix entries is used only to prove
that certain amplitudes vanish. Probabilities are taken at the output.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace Gacs.Hybrid

variable {Ω Y : Type*} [Fintype Ω]

abbrev Ket (Ω : Type*) := EuclideanSpace ℂ Ω

/-- Read a function of the final basis index. -/
def born [MeasurableSpace Y] (read : Ω → Y) (v : Ket Ω) : Measure Y :=
  Measure.sum fun a => ((‖v a‖₊ : ℝ≥0∞) ^ 2) • Measure.dirac (read a)

/-- Orthogonal projection onto the span of a set of labels. -/
def select (B : Set Ω) : Ket Ω →+ Ket Ω := by
  classical
  exact {
    toFun v := WithLp.toLp 2 fun a => if a ∈ B then v a else 0
    map_zero' := by ext; simp
    map_add' := by intro v w; ext; simp [ite_add_ite] }

omit [Fintype Ω] in
theorem select_apply (B : Set Ω) [DecidablePred (· ∈ B)] (v : Ket Ω) (a : Ω) :
    select B v a = if a ∈ B then v a else 0 := by
  classical
  by_cases h : a ∈ B <;> simp [select, h]

theorem select_le (B : Set Ω) (v : Ket Ω) : ‖select B v‖₊ ≤ ‖v‖₊ := by
  classical
  rw [PiLp.nnNorm_eq_of_L2, PiLp.nnNorm_eq_of_L2]
  apply NNReal.sqrt.monotone
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : a ∈ B <;> simp [select_apply, h]

theorem born_apply [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (read : Ω → Y) (v : Ket Ω) (B : Set Y) :
    born read v B = (‖select (read ⁻¹' B) v‖₊ ^ 2 : ℝ≥0) := by
  classical
  rw [born, Measure.sum_apply_of_countable, tsum_fintype, PiLp.nnNorm_eq_of_L2,
    NNReal.sq_sqrt, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : read a ∈ B <;>
    simp [Measure.dirac_apply, Set.indicator, select_apply, h]

theorem born_isProbability [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (read : Ω → Y) {v : Ket Ω} (hv : ‖v‖₊ = 1) :
    IsProbabilityMeasure (born read v) := by
  refine ⟨?_⟩
  have h : select (read ⁻¹' Set.univ) v = v := by
    classical
    ext a
    simp [select_apply]
  rw [born_apply, h, hv]
  simp

variable [DecidableEq Ω]

/-- A possible transition of basis labels. For a complex-linear gate this just says
that its matrix entry from `a` to `b` is nonzero. -/
def Entry (V : Ket Ω →+ Ket Ω) (a b : Ω) : Prop :=
  ∃ z : ℂ, V (EuclideanSpace.single a z) b ≠ 0

theorem entry_of_output {V : Ket Ω →+ Ket Ω} {v : Ket Ω} {b : Ω}
    (h : V v b ≠ 0) : ∃ a, v a ≠ 0 ∧ Entry V a b := by
  have hv : (∑ a, EuclideanSpace.single a (v a)) = v := by
    ext a
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  by_contra! hn
  apply h
  rw [← hv, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : v a = 0
  · have he : EuclideanSpace.single a (0 : ℂ) = 0 := (PiLp.single_eq_zero_iff 2 a).mpr rfl
    simp [ha, he]
  · by_contra hb
    exact hn a ha ⟨v a, hb⟩

namespace Circuit

variable (c : Circuit (Ket Ω))

theorem entry_gate {A D : Finset ℕ} {i : ℕ} {a b : Ω}
    (h : Entry (c.gate A D i) a b) :
    Entry (c.actual i) a b ∨ Entry (c.ideal i) a b := by
  unfold gate at h
  split at h
  · obtain ⟨z, hz⟩ := h
    by_cases ha : c.actual i (EuclideanSpace.single a z) b = 0
    · right
      exact ⟨z, by intro he; simp [ha, he] at hz⟩
    · exact Or.inl ⟨z, ha⟩
  · split at h
    · exact Or.inr h
    · exact Or.inl h

/-- A nonzero final coefficient requires a path of nonzero matrix entries.
We do not assign a probability to this path. -/
theorem path {A D : Finset ℕ} {v : Ket Ω} {n : ℕ} {b : Ω}
    (h : c.run A D v n b ≠ 0) :
    ∃ a : ℕ → Ω, a n = b ∧ v (a 0) ≠ 0 ∧
      ∀ i < n, Entry (c.gate A D i) (a i) (a (i+1)) := by
  induction n generalizing b with
  | zero => exact ⟨fun _ => b, rfl, h, fun i hi => by omega⟩
  | succ n ih =>
    rw [run] at h
    obtain ⟨b', hb', he⟩ := entry_of_output h
    obtain ⟨a, ha, hv, hp⟩ := ih hb'
    refine ⟨Function.update a (n+1) b, Function.update_self .., by simpa, ?_⟩
    intro i hi
    by_cases hy : i = n
    · subst i
      simpa [ha] using he
    · rw [Function.update_of_ne (by omega : i ≠ n+1),
        Function.update_of_ne (by omega : i+1 ≠ n+1)]
      exact hp i (by omega)

/-- An event ruled out by ideal operations near any one of the tests has exponentially
small Born probability. The only path hypothesis concerns the reference operations
in one neighborhood at a time and the possible matrix entries outside it. -/
theorem born_weighted {U : Type*} (n : ℕ) (v : Ket Ω) (hv : ‖v‖₊ ≤ 1)
    (B : Set Ω) (H : Finset U) (C : U → Finset ℕ) (z : U → ℝ≥0)
    (hz : ∀ u ∈ H, 1 ≤ z u) (hc : ∀ u ∈ H, ∀ i ∈ C u, i < n)
    (had : ∀ u ∈ H, (∑ i ∈ C u, c.cost i * ∏ w ∈ H with i ∈ C w, z w) ≤ 1)
    (hpath : ∀ u ∈ H, ∀ a : ℕ → Ω, v (a 0) ≠ 0 →
      (∀ i < n, Entry (c.actual i) (a i) (a (i+1)) ∨ Entry (c.ideal i) (a i) (a (i+1))) →
      (∀ i ∈ C u, Entry (c.ideal i) (a i) (a (i+1))) → a n ∉ B) :
    ‖select B (c.run ∅ ∅ v n)‖₊ ^ 2 ≤ (∏ u ∈ H, z u)⁻¹ ^ 2 := by
  classical
  have hpos : 0 < ∏ u ∈ H, z u := Finset.prod_pos fun u hu => lt_of_lt_of_le zero_lt_one (hz u hu)
  apply pow_le_pow_left₀ (by simp)
  rw [← one_div, le_div_iff₀ hpos]
  refine (c.amplitude n v (select B) (select_le B) H C z hz hc had ?_).trans hv
  intro u hu A D hD hA
  ext b
  rw [select_apply]
  split
  · rename_i hb
    change c.run A D v n b = 0
    by_contra hn
    obtain ⟨a, ha, hi, hp⟩ := c.path hn
    refine hpath u hu a hi (fun i h => c.entry_gate (hp i h)) (fun i h => ?_) (by simpa [ha])
    have hd := Finset.disjoint_left.mp hD (hA h)
    simpa [gate, hd, hA h] using hp i (hc u hu i h)
  · rfl

end Circuit
end Gacs.Hybrid
