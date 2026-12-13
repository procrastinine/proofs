module

public import Mbl.Memory.Family
public import Mbl.Memory.Timescale
public import Mbl.Memory.LocalMemory

/-!
# Finite active intervals in a diluted chain

The nearest inactive sites on both sides of a specified center isolate a
finite interval. Their distances have exponential tails if the probability
of simultaneous activity at prescribed sites decays exponentially. The
proof permits correlations between the activity pattern and the longitudinal
fields, and treats a missing site as inactive.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

open MeasureTheory Mbl.Probability
open scoped ENNReal

variable {I : Type*} [DecidableEq I] {S T U : Finset I}

section Energy

variable {σ : I → Type*} {D : Config σ → ℝ}

omit [DecidableEq I] in
theorem Influence.enlarge (h : Influence D S T) (htu : T ⊆ U) : Influence D S U :=
  fun x y hxy u v huv hx hy => h x y hxy u v huv (fun i hi => hx i (htu hi))
    (fun i hi => hy i (htu hi))

/-- Joining transition sets uses a telescoping difference of energies. -/
theorem Influence.union (hs : Influence D S U) (ht : Influence D T U) :
    Influence D (S ∪ T) U := by
  intro x y hxy u v huv hxu hyv
  let f : Config σ → Config σ → Config σ :=
    fun x y => patch S (fun i => y i) x
  have hout (a b : Config σ) (h : Outside (S ∪ T) a b) : Outside T (f a b) b := by
    intro i hi
    by_cases his : i ∈ S
    · exact patch_eq his a b
    · have hin : i ∉ S ∪ T := fun e => (Finset.mem_union.mp e).elim his hi
      simpa [f, patch, his] using h i hin
  have hf (i : I) (hi : i ∈ U) : f x y i = f u v i := by
    by_cases his : i ∈ S
    · exact (patch_eq his x y).trans ((hyv i hi).trans (patch_eq his u v).symm)
    · simpa [f, patch, his] using hxu i hi
  have h₁ := hs x (f x y) (patch_outside _ _ _) u (f u v) (patch_outside _ _ _) hxu hf
  have h₂ := ht (f x y) y (hout _ _ hxy) (f u v) v (hout _ _ huv) hf hyv
  linarith

theorem influence_of_sites (h : ∀ i ∈ S, Influence D {i} T) : Influence D S T := by
  induction S using Finset.induction_on with
  | empty =>
    intro x y hxy u v huv _ _
    have e : x = y := funext fun i => hxy _ (Finset.notMem_empty i)
    have f : u = v := funext fun i => huv _ (Finset.notMem_empty i)
    rw [e, f, sub_self, sub_self]
  | @insert i s _ ih =>
    rw [Finset.insert_eq]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Energy

namespace Chain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Ω → I → Prop} {b : ℝ≥0∞} {p : I → ℤ} {j : I} {n : ℕ}

/-- An exponential bound on simultaneous activity at prescribed sites. -/
def RunBound (μ : Measure Ω) (α : Ω → I → Prop) (b : ℝ≥0∞) : Prop :=
  ∀ s : Finset I, μ {ω | ∀ i ∈ s, α ω i} ≤ b ^ s.card

/-- A missing position is always a valid barrier. -/
def Vacancy (p : I → ℤ) (A : I → Prop) (u : ℤ) : Prop :=
  ∀ i, p i = u → ¬ A i

/-- A vacancy among the first `n` positions on either side. -/
def Isolated (p : I → ℤ) (A : I → Prop) (j : I) (n : ℕ) : Prop :=
  (∃ l : Fin n, Vacancy p A (p j - (l.val + 1 : ℤ))) ∧
  (∃ r : Fin n, Vacancy p A (p j + (r.val + 1 : ℤ)))

omit [DecidableEq I] in
/-- Independent site variables satisfy the hypothesis as soon as each
site is active with probability at most `b`. -/
theorem runBound_pi [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : (i : I) → Set (X i)) (ha : ∀ i, ν i (A i) ≤ b) :
    RunBound (Measure.pi ν) (fun ω i => ω i ∈ A i) b := by
  intro s
  change Measure.pi ν ((s : Set I).pi A) ≤ b ^ s.card
  rw [Measure.pi_pi_finset]
  exact (Finset.prod_le_prod (g := fun _ => b) (fun i _ => ha i)).trans_eq
    (Finset.prod_const b)

theorem RunBound.no_vacancy (hα : RunBound μ α b) (hp : Function.Injective p)
    {u : Fin n → ℤ} (hu : Function.Injective u) :
    μ {ω | ¬ ∃ k, Vacancy p (α ω) (u k)} ≤ b ^ n := by
  let E := {ω | ¬ ∃ k, Vacancy p (α ω) (u k)}
  rcases E.eq_empty_or_nonempty with he | he
  · rw [show {ω | ¬ ∃ k, Vacancy p (α ω) (u k)} = ∅ from he]
    simp
  · obtain ⟨ω₀, hω⟩ := he
    change ¬ ∃ k, Vacancy _ _ _ at hω
    unfold Vacancy at hω
    push Not at hω
    choose f hf _ using hω
    have hin : Function.Injective f := by
      intro k l h
      apply hu
      rw [← hf, ← hf, h]
    let s := Finset.univ.image f
    have hc : s.card = n := by simp [s, Finset.card_image_of_injective _ hin]
    refine (measure_mono ?_).trans ((hα s).trans_eq (congrArg (b ^ ·) hc))
    intro ω h i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    change ¬ ∃ k, Vacancy _ _ _ at h
    unfold Vacancy at h
    push Not at h
    obtain ⟨i, hi, hαi⟩ := h k
    exact (hp (hi.trans (hf k).symm)) ▸ hαi

theorem RunBound.isolation_failure (hα : RunBound μ α b) (hp : Function.Injective p)
    (j : I) (n : ℕ) : μ {ω | ¬ Isolated p (α ω) j n} ≤ 2 * b ^ n := by
  let u : Fin n → ℤ := fun k => p j - (k.val + 1 : ℤ)
  let v : Fin n → ℤ := fun k => p j + (k.val + 1 : ℤ)
  have hu : Function.Injective u := by intro x y he; unfold u at he; omega
  have hv : Function.Injective v := by intro x y he; unfold v at he; omega
  rw [two_mul]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (hα.no_vacancy hp hu) (hα.no_vacancy hp hv)))
  intro ω h
  by_cases hl : ∃ k, Vacancy p (α ω) (u k)
  · exact Or.inr fun hr => h ⟨hl, hr⟩
  · exact Or.inl hl

variable [Fintype I]

omit [DecidableEq I] in
/-- Two inactive positions give a region with a frozen boundary, possibly
truncated by the ends of the chain. -/
theorem Isolated.regions {A : I → Prop} (h : Isolated p A j (n + 1)) :
    ∃ S T : Finset I, j ∈ S ∧ S ⊆ T ∧ S ⊆ ball p j 1 n ∧ T ⊆ ball p j 1 (n + 1) ∧
      (∀ i ∈ S, ∀ k, |p k - p i| ≤ 1 → k ∈ T) ∧ (∀ i ∈ T, A i → i ∈ S) := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := h
  let a := p j - (l.val + 1 : ℤ)
  let b := p j + (r.val + 1 : ℤ)
  let S := Finset.univ.filter fun i => a < p i ∧ p i < b
  let T := Finset.univ.filter fun i => a ≤ p i ∧ p i ≤ b
  have hs (i : I) : i ∈ S ↔ a < p i ∧ p i < b := by simp [S]
  have ht (i : I) : i ∈ T ↔ a ≤ p i ∧ p i ≤ b := by simp [T]
  refine ⟨S, T, (hs j).mpr (by unfold a b; omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have he := (hs i).mp hi
    exact (ht i).mpr ⟨he.1.le, he.2.le⟩
  · intro i hi
    have he := (hs i).mp hi
    unfold a b at he
    rw [mem_ball, abs_le]
    omega
  · intro i hi
    have he := (ht i).mp hi
    unfold a b at he
    rw [mem_ball, abs_le]
    omega
  · intro i hi k hk
    have he := (hs i).mp hi
    rw [abs_le] at hk
    exact (ht k).mpr (by omega)
  · intro i hi hai
    have he := (ht i).mp hi
    have h₁ : p i ≠ a := fun ha => hl i ha hai
    have h₂ : p i ≠ b := fun hb => hr i hb hai
    exact (hs i).mpr (by omega)

theorem FiniteRange.neighborhood {W : Bits I → ℝ} (hw : FiniteRange p 1 W)
    (h : ∀ i ∈ S, ∀ k, |p k - p i| ≤ 1 → k ∈ T) : Influence W S T := by
  refine influence_of_sites fun i hi => ?_
  refine ((hw i 0).restrict (Finset.singleton_subset_iff.mpr (center _ _ _))).enlarge ?_
  intro k hk
  exact h i hi k (by simpa using mem_ball.mp hk)

end Chain

end Ising
end Mbl.Memory
