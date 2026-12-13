module

public import Mbl.Probability.Leibniz
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Ordered mixed directional derivatives

Labels specify an order of differentiation and can point in repeated
directions. We need no exchange of derivatives. Ordinary one-variable
product rules in a neighborhood give the mixed product formula.
-/

@[expose] public section
noncomputable section

open Filter Finset
open scoped Topology ContDiff

namespace Mbl.Probability.Jet

variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A list of directions, with the outermost derivative first. -/
def word (d : α → E) (f : E → F) : List α → E → F
  | [] => f
  | a :: l => fun x => fderiv ℝ (word d f l) x (d a)

lemma word_contDiff (d : α → E) (l : List α) {n : ℕ} {x : E} {f : E → F}
    (hf : ContDiffAt ℝ ((n + l.length : ℕ) : ℕ∞ω) f x) :
    ContDiffAt ℝ n (word d f l) x := by
  induction l generalizing n with
  | nil => simpa [word] using hf
  | cons a l ih =>
    have h : ContDiffAt ℝ (((n + 1 : ℕ)) : ℕ∞ω) (word d f l) x := by
      apply ih
      rw [show n + 1 + l.length = n + (a :: l).length by simp; omega]
      exact hf
    rw [word]
    exact (h.fderiv_right (by simp)).clm_apply contDiffAt_const

variable [LinearOrder α] {d : α → E} {x : E}

/-- The derivative in a finite set of labelled directions. -/
def mixed (d : α → E) (f : E → F) (S : Finset α) := word d f (S.sort (· ≤ ·))

@[simp] lemma mixed_empty (f : E → F) : mixed d f ∅ = f := by simp [mixed, word]

lemma before_notMem {i : α} {S : Finset α} (h : ∀ j ∈ S, i < j) : i ∉ S :=
  fun hi => lt_irrefl i (h i hi)

lemma mixed_insert {i : α} {S : Finset α} (hi : ∀ j ∈ S, i < j) (f : E → F) :
    mixed d f (insert i S) = fun y => fderiv ℝ (mixed d f S) y (d i) := by
  rw [mixed, sort_insert _ (fun j hj => (hi j hj).le) (before_notMem hi), word]
  rfl

/-- A collection of local derivatives specified by one-variable tests. -/
def Table (d : α → E) (x : E) (f : Finset α → E → F) : Prop :=
  ∀ i S, (∀ j ∈ S, i < j) → ∀ᶠ y in 𝓝 x,
    HasDerivAt (fun t : ℝ => f S (y + t • d i)) (f (insert i S) y) 0

theorem table_mixed [Fintype α] {f : E → F}
    (hf : ContDiffAt ℝ (Fintype.card α) f x) (d : α → E) : Table d x (mixed d f) := by
  intro i S hi
  have hc : 1 + (S.sort (· ≤ ·)).length ≤ Fintype.card α := by
    rw [length_sort, add_comm, ← card_insert_of_notMem (before_notMem hi)]
    exact card_le_univ _
  have h : ContDiffAt ℝ 1 (mixed d f S) x := by
    simpa [mixed] using word_contDiff d (S.sort (· ≤ ·)) (n := 1) (hf.of_le (by exact_mod_cast hc))
  rw [mixed_insert hi]
  filter_upwards [h.eventually (by simp)] with y hy
  let g := fun t : ℝ => y + t • d i
  have hg : HasDerivAt g (d i) 0 := by
    simpa [g] using ((hasDerivAt_id' (0 : ℝ)).smul_const (d i)).const_add y
  have h0 : g 0 = y := by simp [g]
  have hh : DifferentiableAt ℝ (mixed d f S) (g 0) := by
    rw [h0]
    exact hy.differentiableAt (by simp)
  have ht := hh.hasFDerivAt.comp_hasDerivAt 0 hg
  rw [h0] at ht
  exact ht

namespace Table

variable {f g : Finset α → E → F}

theorem congr (hf : Table d x f) (hg : Table d x g) (h : f ∅ =ᶠ[𝓝 x] g ∅) (S : Finset α) :
    f S =ᶠ[𝓝 x] g S := by
  induction S using induction_on_min with
  | empty => exact h
  | insert i S hi ih =>
    filter_upwards [ih.eventuallyEq_nhds, hf i S hi, hg i S hi] with y he h₁ h₂
    have ht : Tendsto (fun t : ℝ => y + t • d i) (𝓝 0) (𝓝 y) := by
      simpa using (show Continuous (fun t : ℝ => y + t • d i) by fun_prop).tendsto 0
    exact h₁.unique (h₂.congr_of_eventuallyEq (he.comp_tendsto ht))

lemma const (d : α → E) (x : E) (c : F) :
    Table d x (fun S _ => if S = ∅ then c else 0) := by
  intro i S _
  filter_upwards with y
  simp only [insert_ne_empty, ite_false]
  exact hasDerivAt_const _ _

lemma sum {κ : Type*} (U : Finset κ) {v : κ → Finset α → E → F}
    (hv : ∀ k ∈ U, Table d x (v k)) :
    Table d x (fun S y => ∑ k ∈ U, v k S y) := by
  intro i S hi
  filter_upwards [(U.eventually_all).mpr (fun k hk => hv k hk i S hi)] with y hy
  exact HasDerivAt.fun_sum (A := fun k t => v k S (y + t • d i)) hy

lemma ofReal {v : Finset α → E → ℝ} (h : Table d x v) :
    Table d x (fun S y => (v S y : ℂ)) := by
  intro i S hi
  exact (h i S hi).mono fun _ hh => hh.ofReal_comp

lemma star {v : Finset α → E → ℂ} (h : Table d x v) :
    Table d x (fun S y => star (v S y)) := by
  intro i S hi
  exact (h i S hi).mono fun _ hh => hh.star

lemma mul {u v : Finset α → E → ℂ} (hu : Table d x u) (hv : Table d x v) :
    Table d x (fun S y => pair (fun A B => u A y * v B y) S) := by
  intro i S hi
  have h (T : Finset α) (hT : T ∈ S.powerset) :
      ∀ᶠ y in 𝓝 x, HasDerivAt
        (fun t : ℝ => u T (y + t • d i) * v (S \ T) (y + t • d i))
        (u (insert i T) y * v (S \ T) y + u T y * v (insert i (S \ T)) y) 0 := by
    filter_upwards [hu i T (fun j hj => hi j (mem_powerset.mp hT hj)),
      hv i (S \ T) (fun j hj => hi j (mem_sdiff.mp hj).1)] with y h₁ h₂
    simpa using h₁.fun_mul h₂
  filter_upwards [S.powerset.eventually_all.mpr h] with y hy
  rw [pair_insert (before_notMem hi)]
  simp only [pair, ← sum_add_distrib]
  exact HasDerivAt.fun_sum
    (A := fun T t => u T (y + t • d i) * v (S \ T) (y + t • d i)) hy

end Table

end Mbl.Probability.Jet
