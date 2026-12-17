import Kpz.Yangian.HighestSupport

/-!
# Finite Dynkin diagrams and the candidate table

Nodes are numbered from one. The highest-root marks and the
adjoint fundamental nodes use Bourbaki's numbering. Subdiagram
embeddings are checked by equality of each restricted Cartan
matrix entry, including the orientation of multiple bonds.
-/

namespace Kpz.Yangian

inductive Dynkin
  | A (r : ℕ) | B (r : ℕ) | C (r : ℕ) | D (r : ℕ)
  | E6 | E7 | E8 | F4 | G2
  deriving DecidableEq

namespace Dynkin

def rank : Dynkin → ℕ
  | A r | B r | C r | D r => r
  | E6 => 6 | E7 => 7 | E8 => 8 | F4 => 4 | G2 => 2

def Valid : Dynkin → Prop
  | A r => 1 ≤ r
  | B r | C r => 2 ≤ r
  | D r => 4 ≤ r
  | _ => True

/-- The coefficient of a node in the highest root. -/
def mark : Dynkin → ℕ → ℕ
  | A _, _ => 1
  | B _, i => if i = 1 then 1 else 2
  | C r, i => if i = r then 1 else 2
  | D r, i => if i = 1 ∨ i + 1 = r ∨ i = r then 1 else 2
  | E6, i => if i = 1 ∨ i = 6 then 1 else if i = 4 then 3 else 2
  | E7, i => if i = 7 then 1 else if i = 4 then 4 else if i = 3 ∨ i = 5 then 3 else 2
  | E8, i => if i = 1 ∨ i = 8 then 2 else if i = 2 ∨ i = 7 then 3 else
      if i = 3 ∨ i = 6 then 4 else if i = 5 then 5 else 6
  | F4, i => if i = 2 then 3 else if i = 3 then 4 else 2
  | G2, i => if i = 1 then 3 else 2

/-- Node of the adjoint representation when it is fundamental.
The value zero denotes the absence of such a node. -/
def adjoint : Dynkin → ℕ
  | B r => if 3 ≤ r then 2 else 0
  | D _ => 2
  | E6 => 2 | E7 => 1 | E8 => 8
  | F4 => 1 | G2 => 2
  | _ => 0

/-- Candidate weights mωᵢ for the local test, for positive m
and a node i of the diagram. -/
def Listed : Dynkin → ℕ → ℕ → Prop
  | A _, _, _ => True
  | B r, i, m => i = 1 ∨ i = r ∧ m = 1
  | C r, i, m => i = r ∨ m = 1
  | D r, i, _ => i = 1 ∨ i + 1 = r ∨ i = r
  | E6, i, _ => i = 1 ∨ i = 6
  | E7, i, _ => i = 7
  | E8, _, _ => False
  | F4, i, m => i = 4 ∧ m = 1
  | G2, i, m => i = 1 ∧ m = 1

theorem listed_mark {T : Dynkin} {i : ℕ} (h : T.mark i = 1) (m : ℕ) :
    T.Listed i m := by
  cases T <;> simp only [mark,Listed] at * <;> split_ifs at h <;> omega

def branch (r i j : ℕ) : Bool :=
  (j == i+1 && j < r) || (i == r-2 && j == r)

private def eBranch (i j : ℕ) : Bool :=
  (i == 1 && j == 3) || (i == 2 && j == 4) || (3 ≤ i && j == i+1)

/-- The first index is the coroot. -/
def cartan (T : Dynkin) (i j : ℕ) : ℤ :=
  if i = j then 2 else
  match T with
  | D r => if branch r i j || branch r j i then -1 else 0
  | E6 | E7 | E8 => if eBranch i j || eBranch j i then -1 else 0
  | B r => if i = r ∧ j + 1 = r then -2 else if i + 1 = j ∨ j + 1 = i then -1 else 0
  | C r => if j = r ∧ i + 1 = r then -2 else if i + 1 = j ∨ j + 1 = i then -1 else 0
  | F4 => if i = 3 ∧ j = 2 then -2 else if i + 1 = j ∨ j + 1 = i then -1 else 0
  | G2 => if i = 1 then -3 else -1
  | A _ => if i + 1 = j ∨ j + 1 = i then -1 else 0

structure Embedding (S T : Dynkin) where
  e : ℕ → ℕ
  valid : S.Valid
  range : ∀ i, 1 ≤ i → i ≤ S.rank → 1 ≤ e i ∧ e i ≤ T.rank
  injective : ∀ i j, 1 ≤ i → i ≤ S.rank → 1 ≤ j → j ≤ S.rank → e i = e j → i = j
  entry : ∀ i j, 1 ≤ i → i ≤ S.rank → 1 ≤ j → j ≤ S.rank →
    T.cartan (e i) (e j) = S.cartan i j

def ContainsAdjoint (T : Dynkin) (i : ℕ) : Prop :=
  ∃ S, ∃ f : Embedding S T, 1 ≤ S.adjoint ∧ S.adjoint ≤ S.rank ∧ f.e S.adjoint = i

theorem contains_self {T : Dynkin} (h : T.Valid) (h₁ : 1 ≤ T.adjoint)
    (h₂ : T.adjoint ≤ T.rank) : T.ContainsAdjoint T.adjoint := by
  let f : Embedding T T := ⟨id,h,fun _ hi hj => ⟨hi,hj⟩,fun _ _ _ _ _ _ he => he,
    fun _ _ _ _ _ _ => rfl⟩
  exact ⟨T,f,h₁,h₂,rfl⟩

lemma contains_B {r i : ℕ} (hi : 2 ≤ i) (hr : i < r) : (B r).ContainsAdjoint i := by
  let f : Embedding (B (r-i+2)) (B r) :=
    { e := fun j => j + (i-2)
      valid := by simp [Valid]
      range := by intro j hj hj'; simp only [rank] at *; omega
      injective := by intros; omega
      entry := by
        intro j k hj hj' hk hk'
        simp only [rank,cartan] at *
        split_ifs <;> omega }
  refine ⟨_,f,?_,?_,?_⟩ <;> simp only [f,adjoint,rank] <;> split_ifs <;> omega

lemma contains_D {r i : ℕ} (hi : 2 ≤ i) (hr : i + 2 ≤ r) : (D r).ContainsAdjoint i := by
  let f : Embedding (D (r-i+2)) (D r) :=
    { e := fun j => j + (i-2)
      valid := by simp [Valid]; omega
      range := by intro j hj hj'; simp only [rank] at *; omega
      injective := by intros; omega
      entry := by
        intro j k hj hj' hk hk'
        simp [rank,cartan,branch] at *
        split_ifs <;> omega }
  refine ⟨_,f,?_,?_,?_⟩ <;> simp only [f,adjoint,rank] <;> omega

/-- A finite check of a subdiagram embedding, with the central
nodes and multiple bonds tested in the same way as other entries. -/
def Check (S T : Dynkin) (e : ℕ → ℕ) : Prop :=
  ∀ i : Fin S.rank, (1 ≤ e (i.val+1) ∧ e (i.val+1) ≤ T.rank) ∧ ∀ j : Fin S.rank,
    (e (i.val+1) = e (j.val+1) → i.val = j.val) ∧
    T.cartan (e (i.val+1)) (e (j.val+1)) = S.cartan (i.val+1) (j.val+1)

instance (S T : Dynkin) (e : ℕ → ℕ) : Decidable (Check S T e) := by
  unfold Check
  infer_instance

theorem of_check {S T : Dynkin} {e : ℕ → ℕ} (hs : S.Valid) (hc : Check S T e) :
    ∃ f : Embedding S T, f.e = e := by
  refine ⟨⟨e,hs,?_,?_,?_⟩,rfl⟩
  · rintro (_|i) hi hi'
    · omega
    exact (hc ⟨i,by omega⟩).1
  · rintro (_|i) (_|j) hi hi' hj hj' he <;> try omega
    have hh : i = j := ((hc ⟨i,by omega⟩).2 ⟨j,by omega⟩).1 he
    exact congrArg Nat.succ hh
  · rintro (_|i) (_|j) hi hi' hj hj' <;> try omega
    exact ((hc ⟨i,by omega⟩).2 ⟨j,by omega⟩).2

lemma contains_of_check (S : Dynkin) {T : Dynkin} (e : ℕ → ℕ)
    (hs : S.Valid) (h₁ : 1 ≤ S.adjoint) (h₂ : S.adjoint ≤ S.rank)
    (hc : Check S T e) : T.ContainsAdjoint (e S.adjoint) := by
  obtain ⟨f,hf⟩ := of_check hs hc
  exact ⟨S,f,h₁,h₂,by rw [hf]⟩

theorem ContainsAdjoint.extend {S T : Dynkin} {i : ℕ} (h : S.ContainsAdjoint i)
    (hr : S.rank ≤ T.rank) (he : ∀ j k, S.cartan j k = T.cartan j k) :
    T.ContainsAdjoint i := by
  obtain ⟨U,f,h₁,h₂,hi⟩ := h
  let g : Embedding U T :=
    { e := f.e
      valid := f.valid
      range := fun j hj hj' =>
        ⟨(f.range j hj hj').1,(f.range j hj hj').2.trans hr⟩
      injective := f.injective
      entry := fun j k hj hj' hk hk' => by rw [← he,f.entry j k hj hj' hk hk'] }
  exact ⟨U,g,h₁,h₂,hi⟩

lemma contains_E6 {i : ℕ} (hl : 2 ≤ i) (hr : i ≤ 5) : E6.ContainsAdjoint i := by
  interval_cases i
  · exact contains_self (T := E6) trivial (by decide) (by decide)
  · exact contains_of_check (D 5) (T := E6) (fun j => [0,1,3,4,2,5].getD j 0)
      (by simp [Valid]) (by decide) (by decide) (by decide)
  · exact contains_of_check (D 4) (T := E6) (fun j => [0,3,4,2,5].getD j 0)
      (by simp [Valid]) (by decide) (by decide) (by decide)
  · exact contains_of_check (D 5) (T := E6) (fun j => [0,6,5,4,2,3].getD j 0)
      (by simp [Valid]) (by decide) (by decide) (by decide)

lemma contains_E7 {i : ℕ} (hl : 1 ≤ i) (hr : i ≤ 6) : E7.ContainsAdjoint i := by
  by_cases h : i = 1
  · subst i
    exact contains_self (T := E7) trivial (by decide) (by decide)
  by_cases h' : i = 6
  · subst i
    exact contains_of_check (D 6) (T := E7) (fun j => [0,7,6,5,4,2,3].getD j 0)
      (by simp [Valid]) (by decide) (by decide) (by decide)
  exact (contains_E6 (i := i) (by omega) (by omega)).extend (by decide) (fun _ _ => rfl)

lemma contains_E8 {i : ℕ} (hl : 1 ≤ i) (hr : i ≤ 8) : E8.ContainsAdjoint i := by
  by_cases h : i = 8
  · subst i
    exact contains_self (T := E8) trivial (by decide) (by decide)
  by_cases h' : i = 7
  · subst i
    exact contains_of_check (D 7) (T := E8) (fun j => [0,8,7,6,5,4,2,3].getD j 0)
      (by simp [Valid]) (by decide) (by decide) (by decide)
  exact (contains_E7 hl (by omega)).extend (by decide) (fun _ _ => rfl)

lemma contains_F4 {i : ℕ} (hl : 1 ≤ i) (hr : i ≤ 2) : F4.ContainsAdjoint i := by
  interval_cases i
  · exact contains_self (T := F4) trivial (by decide) (by decide)
  · exact contains_of_check (B 3) (T := F4) id
      (by simp [Valid]) (by decide) (by decide) (by decide)

/-- Apart from the third node of F₄, every excluded fundamental
weight restricts to an adjoint fundamental weight on a Levi subdiagram. -/
theorem fundamental_cases {T : Dynkin} {i : ℕ} (hl : 1 ≤ i) (hr : i ≤ T.rank) :
    T.Listed i 1 ∨ T.ContainsAdjoint i ∨ T = F4 ∧ i = 3 := by
  cases T with
  | A r => exact .inl trivial
  | B r =>
    simp only [Listed,rank] at *
    by_cases hi : i = 1 ∨ i = r
    · exact .inl (by simpa using hi)
    exact .inr (.inl (contains_B (by omega) (by omega)))
  | C r => exact .inl (.inr rfl)
  | D r =>
    simp only [Listed,rank] at *
    by_cases hi : i = 1 ∨ i+1 = r ∨ i = r
    · exact .inl hi
    exact .inr (.inl (contains_D (by omega) (by omega)))
  | E6 =>
    simp only [Listed,rank] at *
    by_cases hi : i = 1 ∨ i = 6
    · exact .inl hi
    exact .inr (.inl (contains_E6 (by omega) (by omega)))
  | E7 =>
    simp only [Listed,rank] at *
    by_cases hi : i = 7
    · exact .inl hi
    exact .inr (.inl (contains_E7 hl (by omega)))
  | E8 => exact .inr (.inl (contains_E8 hl hr))
  | F4 =>
    simp only [rank] at hr
    by_cases hi : i = 4
    · exact .inl ⟨hi,rfl⟩
    by_cases h' : i = 3
    · exact .inr (.inr ⟨rfl,h'⟩)
    exact .inr (.inl (contains_F4 hl (by omega)))
  | G2 =>
    simp only [rank] at hr
    interval_cases i
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl (contains_self (T := G2) trivial (by decide) (by decide)))

end Dynkin

end Kpz.Yangian
