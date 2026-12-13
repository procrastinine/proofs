module

public import Monitored.Layer

/-!
# Mixed differences and simultaneous pivotality

Each row specifies either no changes or two distinct bonds. A mixed
difference can be nonzero only if each specified bond can be made
pivotal by varying the other specified bonds. The choices witnessing
different pivotalities need not be compatible.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

variable {E : Type*} [DecidableEq E] {s : Finset E}

def patterns (s : Finset E) : ℕ → Finset (Pattern E)
  | 0 => {[]}
  | n+1 => ((picks s) ×ˢ patterns s n).image fun t => t.1 :: t.2

theorem sum_patterns (s : Finset E) (n : ℕ) (f : Pattern E → ℝ) :
    ∑ l ∈ patterns s (n+1), f l =
    ∑ c ∈ picks s, ∑ l ∈ patterns s n, f (c :: l) := by
  rw [patterns, sum_image, sum_product]
  rintro ⟨c,x⟩ _ ⟨d,y⟩ _ h
  simpa using h

@[simp]
theorem mem_patterns (s : Finset E) (n : ℕ) (c : Pick E) (l : Pattern E) :
    c::l ∈ patterns s (n+1) ↔ c ∈ picks s ∧ l ∈ patterns s n := by
  simp [patterns]

theorem mem_iff_cons (s : Finset E) (n : ℕ) (l : Pattern E) :
    l ∈ patterns s (n+1) ↔ ∃ c ∈ picks s, ∃ u ∈ patterns s n, l = c :: u := by
  cases l <;> simp [patterns]

theorem none_pattern (s : Finset E) (n : ℕ) :
    List.replicate n none ∈ patterns s n := by
  induction n with
  | zero => simp [patterns]
  | succ n ih =>
    rw [List.replicate_succ, mem_patterns]
    exact ⟨none_mem s, ih⟩

/-- Apply the difference in the first row to a test on the whole schedule. -/
def reduce (c : Pick E) (t : Finset E) (f : Config E → ℝ) (y : Config E) :=
  test c t (fun u => f (u::y))

def mixed : Pattern E → (Config E → ℝ) → Config E → ℝ
  | [], f, _ => f []
  | c::l, f, x => mixed l (reduce c (x.headD ∅) f) x.tail

def active : Pattern E → ℕ
  | [] => 0
  | none::l => active l
  | some _::l => active l + 1

theorem mixed_sub (l : Pattern E) (x : Config E) (f g : Config E → ℝ) :
    mixed l (fun u => f u - g u) x = mixed l f x - mixed l g x := by
  induction l generalizing x f g with
  | nil => rfl
  | cons c l ih =>
    have he (t : Finset E) : reduce c t (fun u => f u - g u) =
        fun u => reduce c t f u - reduce c t g u := by
      ext u
      rcases c with _ | ⟨i,j⟩
      · rfl
      · simp only [reduce, test, change]
        ring
    simp only [mixed, he, ih]

theorem mixed_head (c : Pick E) (l : Pattern E) (t : Finset E) (x : Config E)
    (f : Config E → ℝ) :
    mixed (c::l) f (t::x) = test c t (fun u => mixed l (fun y => f (u::y)) x) := by
  rcases c with _ | ⟨i,j⟩
  · rfl
  · rw [mixed]
    unfold reduce
    simp only [List.headD_cons, List.tail_cons, test, change, mixed_sub]

theorem mixed_bound (l : Pattern E) (x : Config E) {f : Config E → ℝ} {M : ℝ}
    (h : ∀ y, |f y| ≤ M) : |mixed l f x| ≤ 4^(active l) * M := by
  induction l generalizing x f M with
  | nil => simpa [mixed, active] using h []
  | cons c l ih =>
    rw [mixed]
    rcases c with _ | ⟨i,j⟩
    · exact ih _ fun y => h (_::y)
    · rw [active, pow_succ, mul_assoc]
      apply ih
      intro y
      simp only [reduce, test, change]
      have h' (a b : Config E) : |f a - f b| ≤ M + M :=
        (abs_sub _ _).trans (add_le_add (h _) (h _))
      exact (abs_sub _ _).trans ((add_le_add (h' _ _) (h' _ _)).trans_eq (by ring))

/-- A completion may vary just the two selected bonds of a chosen row. -/
def fits : Pick E → Finset E → Finset E → Prop
  | none, t, u => u = t
  | some (i,j), t, u => (u.erase i).erase j = (t.erase i).erase j

def completion : Pattern E → Config E → Config E → Prop
  | [], _, y => y = []
  | c::l, x, y => ∃ u v, y = u::v ∧ fits c (x.headD ∅) u ∧ completion l x.tail v

theorem test_witness (c : Pick E) (t : Finset E) {f : Finset E → ℝ}
    (h : test c t f ≠ 0) : ∃ u, fits c t u ∧ f u ≠ 0 := by
  rcases c with _ | ⟨i,j⟩
  · exact ⟨t, rfl, h⟩
  let v := (t.erase i).erase j
  have he (w : Finset E) (h₁ : ∀ a, a ∈ w ↔ a = i ∨ a = j ∨ a ∈ v) :
      fits (some (i,j)) t w := by
    rw [fits]
    ext a
    rw [mem_erase, mem_erase, h₁]
    simp only [v, mem_erase]
    tauto
  by_contra! hn
  have hv := hn v (by simp [fits, v])
  have hi := hn (insert i v) (by simp [fits, v])
  have hj := hn (insert j v) (by
    rw [fits]
    ext a
    simp only [mem_erase, mem_insert, v]
    tauto)
  have hij := hn (insert i (insert j v)) (he _ (by simp))
  apply h
  change f (insert i (insert j v)) - f (insert j v) - (f (insert i v) - f v) = 0
  rw [hij, hj, hi, hv]
  ring

theorem mixed_witness (l : Pattern E) (x : Config E) {f : Config E → ℝ}
    (h : mixed l f x ≠ 0) : ∃ y, completion l x y ∧ f y ≠ 0 := by
  induction l generalizing x f with
  | nil => exact ⟨[], rfl, h⟩
  | cons c l ih =>
    rw [mixed] at h
    obtain ⟨v,hv,hv'⟩ := ih _ h
    obtain ⟨u,hu,hu'⟩ := test_witness c _ hv'
    exact ⟨u::v,⟨u,v,rfl,hu,hv⟩,hu'⟩

/-- A head pair has a completion of the other rows where the
pair difference is nonzero. Some completion of the head leaves
the remaining rows with the same property. -/
def joint : Pattern E → Config E → (Config E → ℝ) → Prop
  | [], _, _ => True
  | c::l, x, f =>
    (∃ y, completion l x.tail y ∧ reduce c (x.headD ∅) f y ≠ 0) ∧
    ∃ u, fits c (x.headD ∅) u ∧ joint l x.tail (fun y => f (u::y))

theorem mixed_joint (l : Pattern E) (x : Config E) {f : Config E → ℝ}
    (h : mixed l f x ≠ 0) : joint l x f := by
  induction l generalizing x f with
  | nil => trivial
  | cons c l ih =>
    refine ⟨mixed_witness l _ (f := reduce c (x.headD ∅) f) h, ?_⟩
    have ht : test c (x.headD ∅) (fun u => mixed l (fun y => f (u::y)) x.tail) ≠ 0 := by
      rw [← mixed_head]
      exact h
    obtain ⟨u,hu,hu'⟩ := test_witness c _ ht
    exact ⟨u,hu,ih _ hu'⟩

theorem test_pivotal {i j : E} (t : Finset E) {f : Finset E → ℝ}
    (h : test (some (i,j)) t f ≠ 0) :
    let v := (t.erase i).erase j
    (f (insert i v) ≠ f v ∨ f (insert i (insert j v)) ≠ f (insert j v)) ∧
    (f (insert j v) ≠ f v ∨ f (insert i (insert j v)) ≠ f (insert i v)) := by
  simp only [test, change] at h
  dsimp
  constructor <;> by_contra! he <;> apply h <;> rw [he.2, he.1] <;> ring

end Monitored.Row
