module

public import Monitored.Transfer

/-!
# Factorization on disjoint supports

For the independent reference law on the same schedule, height
is indexed from the end. This matches the order in the estimate
of the mixed differences.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

variable {E : Type*} {s : Finset E}

def Reads (U : E → Prop) (f : Finset E → ℝ) :=
  ∀ x y : Finset E, (∀ z, U z → (z ∈ x ↔ z ∈ y)) → f x = f y

theorem independent_split {p : ℝ} {U V : E → Prop} (hd : ∀ e, U e → ¬ V e)
    {f g : Finset E → ℝ} (hf : Reads U f) (hg : Reads V g) :
    independent s p (fun t => f t * g t) = independent s p f * independent s p g := by
  classical
  induction s using Finset.induction_on generalizing f g with
  | empty => simp [independent]
  | @insert e s he ih =>
    have add {f : Finset E → ℝ} {U : E → Prop} (h : Reads U f) :
        Reads U (addOne e f) := by
      intro x y hx
      apply h
      intro z hz
      simp only [mem_insert, hx z hz]
    have same {f : Finset E → ℝ} {U : E → Prop} (h : Reads U f) (hn : ¬ U e) :
        addOne e f = f := by
      funext x
      apply h
      intro z hz
      simp [show z ≠ e from fun h' => hn (h' ▸ hz)]
    rw [independent_add s e he, independent_add s e he p f, independent_add s e he p g, ih hf hg,
      show addOne e (fun z => f z * g z) = fun z => addOne e f z * addOne e g z from rfl,
      ih (add hf) (add hg)]
    by_cases hu : U e
    · rw [same hg (hd e hu)]
      ring
    · rw [same hf hu]
      ring

def bitAt : Config E → ℕ × E → Prop
  | [], _ => False
  | t::x, y => (y.1 = x.length ∧ y.2 ∈ t) ∨ bitAt x y

theorem bitAt_lt {x : Config E} {z : ℕ × E} (h : bitAt x z) : z.1 < x.length := by
  induction x with
  | nil => exact h.elim
  | cons t x ih =>
    rw [bitAt] at h
    rw [List.length_cons]
    rcases h with ⟨h,_⟩ | h
    · omega
    · exact Nat.lt_succ_of_lt (ih h)

def Supported (n : ℕ) (U : ℕ × E → Prop) (f : Config E → ℝ) :=
  ∀ x y : Config E, x.length = n → y.length = n →
    (∀ z, U z → (bitAt x z ↔ bitAt y z)) → f x = f y

variable {U V : ℕ × E → Prop} {f g : Config E → ℝ}

theorem Supported.tail {n : ℕ} (h : Supported (n+1) U f) (t : Finset E) :
    Supported n U (fun x => f (t::x)) := by
  intro x y hx hy he
  apply h _ _ (by simp [hx]) (by simp [hy])
  intro z hz
  simp only [bitAt, hx, hy, he z hz]

theorem product_congr (L : List (Layer s)) (he : ∀ x, List.length x = L.length → f x = g x) :
    product L f = product L g := by
  induction L generalizing f g with
  | nil => exact he [] rfl
  | cons a L ih =>
    rw [product,product]
    apply congrArg (independent _ _)
    funext t
    exact ih fun x hx => he (t::x) (by simp [hx])

theorem Supported.head {L : List (Layer s)} (h : Supported (L.length+1) U f) :
    Reads (fun e => U (L.length,e)) (fun t => product L (fun x => f (t::x))) := by
  intro t u he
  apply product_congr
  intro x hx
  apply h _ _ (by simp [hx]) (by simp [hx])
  intro z hz
  by_cases hh : z.1 = L.length
  · have hU : U (L.length,z.2) := by simpa only [← hh] using hz
    simp only [bitAt, hx, hh, he z.2 hU]
  · simp [bitAt, hx, hh]

theorem product_split (L : List (Layer s)) (hd : ∀ e, U e → ¬ V e)
    (hf : Supported L.length U f) (hg : Supported L.length V g) :
    product L (fun x => f x * g x) = product L f * product L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons a L ih =>
    simp only [List.length_cons] at hf hg
    simp only [product, ih (f := fun x => f (_::x)) (g := fun x => g (_::x))
      (hf.tail _) (hg.tail _)]
    exact independent_split (fun e => hd (L.length,e)) (hf.head (L := L)) (hg.head (L := L))

variable {I : Type*} {L : List (Layer s)} {W : I → ℕ × E → Prop}
    {F : I → Config E → ℝ} {A : Finset I}

theorem product_independent (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ e, W i e → ¬ W j e)
    (hf : ∀ i ∈ A, Supported L.length (W i) (F i)) :
    product L (fun x => ∏ i ∈ A, F i x) = ∏ i ∈ A, product L (F i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [product_const]
  | @insert i A hi ih =>
    have hs : ∀ j ∈ A, j ∈ insert i A := fun _ hj => mem_insert_of_mem hj
    have hn (j : I) (hj : j ∈ A) : i ≠ j := by rintro rfl; exact hi hj
    have hsep (e : ℕ × E) (he : W i e) : ¬∃ j ∈ A, W j e := by
      rintro ⟨j,hj,h⟩
      exact hd i (mem_insert_self _ _) j (hs _ hj) (hn _ hj) e he h
    have hsu : Supported L.length (fun e => ∃ j ∈ A, W j e) (fun x => ∏ i ∈ A, F i x) := by
      intro x y hx hy he
      refine prod_congr rfl fun j hj => hf _ (hs _ hj) x y hx hy ?_
      exact fun z hz => he z ⟨j,hj,hz⟩
    simp only [prod_insert hi]
    rw [product_split L hsep (hf i (mem_insert_self _ _)) hsu,
      ih (fun j hj k hk => hd j (hs _ hj) k (hs _ hk)) (fun j hj => hf j (hs _ hj))]

theorem product_nonneg (L : List (Layer s)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ product L f :=
  (abs_nonneg _).trans (product_bound L (f := f) (g := f)
    fun x _ => (abs_of_nonneg (hf x)).le)

theorem product_bound_length (L : List (Layer s))
    (h : ∀ x, x.length = L.length → (∀ u ∈ x, u ⊆ s) → |f x| ≤ g x) :
    |product L f| ≤ product L g := by
  induction L generalizing f g with
  | nil => exact h [] rfl (by simp)
  | cons a L ih =>
    apply independent_bound s a.nonneg a.le_one
    intro u hu
    refine ih (f := fun x => f (u::x)) (g := fun x => g (u::x))
      (fun x hx he => h (u::x) (by simp [hx]) ?_)
    simpa using And.intro (mem_powerset.mp hu) he

def valid (s : Finset E) (n : ℕ) (x : Config E) :=
  x.length = n ∧ ∀ t ∈ x, t ⊆ s

theorem local_tests {q : ℝ} {G : I → Config E → Prop} {H : Config E → Prop}
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ e, W i e → ¬ W j e)
    (hf : ∀ i ∈ A, Supported L.length (W i) (fun x => flag (G i x)))
    (hp : ∀ i ∈ A, product L (fun x => flag (G i x)) ≤ q)
    (h : ∀ x, valid s L.length x → H x → ∀ i ∈ A, G i x) :
    product L (fun x => flag (H x)) ≤ q^A.card := by
  calc
    _ ≤ |product L (fun x => flag (H x))| := le_abs_self _
    _ ≤ product L (fun x => ∏ i ∈ A, flag (G i x)) := by
      apply product_bound_length
      intro x hx ht
      rw [abs_of_nonneg (flag_nonneg _)]
      by_cases hH : H x
      · rw [flag_true hH, prod_eq_one (fun i hi => flag_true (h x ⟨hx,ht⟩ hH i hi))]
      · rw [flag_false hH]
        exact prod_nonneg (fun i _ => flag_nonneg _)
    _ = ∏ i ∈ A, product L (fun x => flag (G i x)) :=
        product_independent (F := fun i x => flag (G i x)) hd hf
    _ ≤ ∏ _i ∈ A, q := prod_le_prod₀ (fun i _ => product_nonneg _ fun x => flag_nonneg (G i x)) hp
    _ = q^A.card := prod_const _

end Monitored.Row
