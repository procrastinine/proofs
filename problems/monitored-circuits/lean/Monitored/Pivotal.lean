module

public import Monitored.Positions
public import Monitored.Locality

/-!
# Changing one bond in a completion

A nonzero mixed difference leaves a separate choice of the other
selected bonds for each marked point. Each choice gives two genuine
configurations differing at just that point.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

variable {E : Type*} [DecidableEq E] {s t u : Finset E} {c : Pick E}
    {l : Pattern E} {n : ℕ} {x y z : Config E}

theorem fits_mem (h : fits c t u) {e : E} (he : e ∈ u) (ht : e ∉ t) :
    ∃ i j, c = some (i,j) ∧ (e = i ∨ e = j) := by
  rcases c with _ | ⟨i,j⟩
  · exact False.elim (ht ((show u = t from h) ▸ he))
  · refine ⟨i,j,rfl,?_⟩
    by_contra! hn
    have ha : e ∈ (u.erase i).erase j := by simp [he, hn.1, hn.2]
    rw [show (u.erase i).erase j = (t.erase i).erase j from h] at ha
    exact ht (by simpa [hn.1, hn.2] using ha)

theorem fits_symm (h : fits c t u) : fits c u t := by
  rcases c with _ | ⟨i,j⟩ <;> simp only [fits] at h ⊢ <;> exact h.symm

theorem fits_subset (h : fits c t u) (hc : c ∈ picks s) (ht : t ⊆ s) : u ⊆ s := by
  intro e he
  by_cases he' : e ∈ t
  · exact ht he'
  obtain ⟨i,j,rfl,hh⟩ := fits_mem h he he'
  obtain ⟨hi,hj,_⟩ := (pair_mem i j).mp hc
  rcases hh with rfl | rfl <;> assumption

theorem completion_length (h : completion l x y) : y.length = l.length := by
  induction l generalizing x y with
  | nil => simp [show y = [] from h]
  | cons c l ih =>
    obtain ⟨t,z,rfl,_,hz⟩ := h
    simp [ih hz]

theorem valid_completion (hl : l ∈ patterns s n) (hx : valid s n x)
    (h : completion l x y) : valid s n y := by
  refine ⟨(completion_length h).trans (length_eq hl), ?_⟩
  induction n generalizing l x y with
  | zero =>
    simp [patterns] at hl
    simp [hl, completion] at h
    simp [h]
  | succ n ih =>
    obtain ⟨c,hc,l,hl',rfl⟩ := (mem_iff_cons s n l).mp hl
    obtain ⟨u,v,rfl,hu,hv⟩ := h
    cases x with
    | nil => simp [valid] at hx
    | cons t x =>
      have ht := hx.2 t (by simp)
      have hx' : valid s n x := ⟨by simpa using hx.1,fun w hw => hx.2 w (by simp [hw])⟩
      simpa only [List.forall_mem_cons] using
        And.intro (fits_subset hu hc ht) (ih hl' hx' hv)

theorem marks_tail (c : Pick E) (l : Pattern E) : marks l ⊆ marks (c::l) := by
  rcases c with _ | ⟨i,j⟩
  · exact Subset.rfl
  · exact fun _ h => mem_insert_of_mem (mem_insert_of_mem h)

theorem fits_away (h : fits c t u) {e : E} (he : (l.length,e) ∉ marks (c::l)) :
    e ∈ u ↔ e ∈ t := by
  constructor
  · intro hu
    by_contra hn
    obtain ⟨i,j,rfl,he'⟩ := fits_mem h hu hn
    rcases he' with rfl | rfl <;> simp [marks] at he
  · intro ht
    by_contra hn
    obtain ⟨i,j,rfl,he'⟩ := fits_mem (fits_symm h) ht hn
    rcases he' with rfl | rfl <;> simp [marks] at he

theorem completion_same (hx : x.length = l.length) (hy : completion l x y)
    {e : ℕ × E} (he : e ∉ marks l) : bitAt x e ↔ bitAt y e := by
  induction l generalizing x y with
  | nil =>
    simp at hx
    simp [hx,show y = [] from hy]
  | cons c l ih =>
    cases x with
    | nil => simp at hx
    | cons t x =>
      obtain ⟨u,v,rfl,hu,hv⟩ := hy
      have h₁ : x.length = l.length := by simpa using hx
      have h₂ := completion_length hv
      simp only [bitAt, h₁, h₂, ih h₁ hv (fun h => he (marks_tail _ _ h))]
      by_cases ha : e.1 = l.length
      · have ha' : (l.length,e.2) ∉ marks (c::l) := by simpa only [← ha] using he
        simp only [fits_away (t := t) hu ha']
      · simp [ha]

theorem pair_alter {i j e : E} {f : Finset E → ℝ} (he : e = i ∨ e = j)
    (h : test (some (i,j)) t f ≠ 0) :
    ∃ v, fits (some (i,j)) t v ∧ fits (some (i,j)) t (insert e v) ∧ f (insert e v) ≠ f v := by
  let b := (t.erase i).erase j
  have hi : fits (some (i,j)) t (insert i b) := by simp [fits,b]
  have hj : fits (some (i,j)) t (insert j b) := by
    rw [fits]; ext a; simp only [mem_erase, mem_insert, b]; tauto
  have hij : fits (some (i,j)) t (insert i (insert j b)) := by
    rw [fits]; ext a; simp only [mem_erase, mem_insert, b]; tauto
  have hb : fits (some (i,j)) t b := by simp [fits,b]
  obtain ⟨h₁,h₂⟩ := test_pivotal t h
  rcases he with rfl | rfl
  · exact h₁.elim (fun ha => ⟨_,hb,hi,ha⟩) (fun ha => ⟨_,hj,hij,ha⟩)
  · rcases h₂ with ha | ha
    · exact ⟨_,hb,hj,ha⟩
    · refine ⟨_,hi,?_,?_⟩
      · rw [insert_comm]; exact hij
      · rw [insert_comm]; exact ha

theorem joint_pivot {f : Config E → ℝ} (h : joint l x f)
    {e : ℕ × E} (he : e ∈ marks l) :
    ∃ y z, completion l x y ∧ completion l x z ∧ f y ≠ f z ∧
      ∀ w, w ≠ e → (bitAt y w ↔ bitAt z w) := by
  induction l generalizing x f with
  | nil => simp [marks] at he
  | cons c l ih =>
    obtain ⟨⟨v,hv,ht⟩,⟨u,hu,hj⟩⟩ := h
    by_cases hem : e ∈ marks l
    · obtain ⟨y,z,hy,hz,hf,he'⟩ := ih hj hem
      refine ⟨u::y,u::z,⟨u,y,rfl,hu,hy⟩,⟨u,z,rfl,hu,hz⟩,hf,?_⟩
      intro w hw
      simp only [bitAt,completion_length hy,completion_length hz,he' w hw]
    · rcases c with _ | ⟨i,j⟩
      · exact False.elim (hem he)
      simp only [marks,mem_insert,hem,or_false] at he
      have hm : e = (l.length,e.2) := by rcases he with rfl | rfl <;> rfl
      have hi : e.2 = i ∨ e.2 = j := by rcases he with rfl | rfl <;> simp
      obtain ⟨b,hb,hb',hne⟩ := pair_alter (t := x.headD ∅) (f := fun a => f (a::v)) hi ht
      refine ⟨insert e.2 b::v,b::v,⟨_,_,rfl,hb',hv⟩,⟨_,_,rfl,hb,hv⟩,hne,?_⟩
      intro w hw
      have hg : w.1 = l.length → w.2 ≠ e.2 := fun h₁ h₂ =>
        hw (Prod.ext (h₁.trans (congrArg Prod.fst hm).symm) h₂)
      by_cases h₁ : w.1 = l.length
      · simp [bitAt, completion_length hv, hg h₁]
      · simp [bitAt, completion_length hv, h₁]

def canPivot (s : Finset E) (n : ℕ) (f : Config E → ℝ)
    (e : ℕ × E) (U : ℕ × E → Prop) (x : Config E) :=
  ∃ y z, valid s n y ∧ valid s n z ∧ f y ≠ f z ∧
    (∀ w, w ≠ e → (bitAt y w ↔ bitAt z w)) ∧
    (∀ w, U w → (bitAt x w ↔ bitAt y w))

omit [DecidableEq E] in
theorem canPivot_local (s : Finset E) (n : ℕ) (f : Config E → ℝ) (e : ℕ × E)
    (U : ℕ × E → Prop) :
    Supported n U (fun x => flag (canPivot s n f e U x)) := by
  intro x y _ _ he
  apply congrArg flag
  apply propext
  constructor
  · rintro ⟨u,v,hu,hv,hne,h₁,h₂⟩
    exact ⟨u,v,hu,hv,hne,h₁,fun w hw => (he w hw).symm.trans (h₂ w hw)⟩
  · rintro ⟨u,v,hu,hv,hne,h₁,h₂⟩
    exact ⟨u,v,hu,hv,hne,h₁,fun w hw => (he w hw).trans (h₂ w hw)⟩

theorem joint_local {f : Config E → ℝ} {U : ℕ × E → Prop}
    (hl : l ∈ patterns s n) (hx : valid s n x) (h : joint l x f)
    {e : ℕ × E} (he : e ∈ marks l) (hc : ∀ w ∈ marks l, ¬ U w) :
    canPivot s n f e U x := by
  obtain ⟨u,v,hu,hv,hne,h₁⟩ := joint_pivot h he
  exact ⟨u,v,valid_completion hl hx hu,valid_completion hl hx hv,hne,h₁,
    fun w hw => completion_same (hx.1.trans (length_eq hl).symm) hu (fun h' => hc w h' hw)⟩

theorem mark_bond (hl : l ∈ patterns s n) {e : ℕ × E} (he : e ∈ marks l) :
    e.2 ∈ s := by
  induction n generalizing l with
  | zero =>
    simp [patterns] at hl
    simp [hl,marks] at he
  | succ n ih =>
    obtain ⟨c,hc,l,hl',rfl⟩ := (mem_iff_cons s n l).mp hl
    rcases c with _ | ⟨i,j⟩
    · exact ih hl' he
    obtain ⟨hi,hj,_⟩ := (pair_mem i j).mp hc
    simp only [marks, mem_insert] at he
    rcases he with rfl | rfl | he
    · exact hj
    · exact hi
    · exact ih hl' he

end Monitored.Row
