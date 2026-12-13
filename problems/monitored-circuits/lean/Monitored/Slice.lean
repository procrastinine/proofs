module

public import Monitored.Decisive
public import Mathlib.Data.Finset.Card

/-!
# A comparison preserving any collection of row counts

Here the patch state space can already be a product of slices.
The two permutations need not use independent coordinates.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

namespace Slice

variable {U X : Type*} (f : U × X → ℝ) (a b : U → U)

def diff (x : U × X) := f x - f (a x.1,x.2)

/-- A change under `b` has a witness under `a` of one sign on all exteriors. -/
def Test :=
  ∀ (u : U) (x : X), f (u,x) ≠ f (b u,x) →
    ∃ v, ((∀ y, 0 ≤ diff f a (v,y)) ∨ (∀ y, diff f a (v,y) ≤ 0)) ∧
      diff f a (v,x) ≠ 0

def pairAt (z : Pair × U × X) := if z.1.1 then f z.2 else f (a z.2.1,z.2.2)

variable {f a b}

theorem Test.controls [Fintype U] (h : Test f a b) (hf : YesNo f) (u : U) (x : X) :
    |diff f b (u,x)| ≤ ∑ v, good (pairAt f a) v x := by
  by_cases he : f (u,x) = f (b u,x)
  · simp only [diff,he,sub_self,abs_zero]
    exact sum_nonneg fun v _ => good_nonneg _ _ _
  obtain ⟨v,hv,he'⟩ := h u x he
  apply le_trans _ (single_le_sum (fun w _ => good_nonneg (pairAt f a) w x) (mem_univ v))
  have hv' : Useful (pairAt f a) v := hv
  have h₁ := hf.gap (sub_ne_zero.mp he')
  rw [good,ite_eq_left hv']
  exact (hf.gap he).le.trans h₁.ge

theorem Test.estimate [Fintype U] [Fintype X] [DecidableEq U] (h : Test f a b) (hf : YesNo f)
    {Q : Table U} {K : Table X} {d : ℝ} (hq : Joint Q) (hk : Joint K) (hδ : Floor Q d)
    (hd : 0 ≤ d) :
    d * score (Q ⊗ₖ K) (diff f b) ≤ (Fintype.card U : ℝ) * score (Q ⊗ₖ K) (diff f a) := by
  let V := ∑ i, score K (delta (pairAt f a) i)
  have hd' : d * V ≤ score (Q ⊗ₖ K) (diff f a) := score_floor hδ hk.psd (diff f a)
  have hV : score (Q ⊗ₖ K) (diff f b) ≤ (Fintype.card U : ℝ) * V := by
    refine score_tensor_le hq hk.psd (diff f b) (fun i => ?_)
    refine (hk.score_le (f := fun x => diff f b (i,x))
      (g := fun x => ∑ v, good (pairAt f a) v x) (h.controls hf i)).trans ?_
    exact (bil_sum hk.psd (good (pairAt f a))).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => good_le _ hk i) (by positivity))
  exact (mul_le_mul_of_nonneg_left hV hd).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hd' (by positivity)))

theorem Test.lift {V : Type*} (h : Test f a b) (p : V → U) (hp : Function.Surjective p)
    {a' b' : V → V} (ha : ∀ v, p (a' v) = a (p v)) (hb : ∀ v, p (b' v) = b (p v)) :
    Test (fun z : V × X => f (p z.1,z.2)) a' b' := by
  intro v x he
  dsimp at he
  rw [hb] at he
  obtain ⟨u,hu,he'⟩ := h _ x he
  obtain ⟨w,rfl⟩ := hp u
  exact ⟨w,by simpa only [diff,ha] using hu,by simpa only [diff,ha] using he'⟩

variable {R : Type*} {W P : R → Type*} {c : R → ℕ}

/-- In each row, W are the bits to be prescribed and P are the positions
at which a bit cannot change the event. Both kinds count towards c. -/
abbrev Rows (W P : R → Type*) (c : R → ℕ) :=
  ∀ r, {s : Finset (W r ⊕ P r) // s.card = c r}

def restrict (v : Rows W P c) (r : R) := (v r).1.toLeft

theorem fill [∀ r, Fintype (W r)] [∀ r, Fintype (P r)]
    (h₁ : ∀ r, Fintype.card (W r) ≤ c r) (h₂ : ∀ r, c r ≤ Fintype.card (P r)) :
    Function.Surjective (restrict (W := W) (P := P) (c := c)) := by
  intro u
  have h (r : R) : ∃ s : Finset (P r), s.card = c r - (u r).card := by
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := univ (α := P r))
      ((Nat.sub_le (c r) (u r).card).trans ((h₂ r).trans_eq card_univ.symm))
    exact ⟨s,hs⟩
  choose s hs using h
  have hg (r : R) : ((u r).disjSum (s r)).card = c r := by
    rw [card_disjSum,hs,Nat.add_sub_of_le ((card_le_univ _).trans (h₁ _))]
  exact ⟨fun r => ⟨_,hg r⟩,funext fun r => toLeft_disjSum⟩

theorem on_rows [∀ r, Fintype (W r)] [∀ r, Fintype (P r)]
    [Fintype (Rows W P c)] [DecidableEq (Rows W P c)] [Fintype X]
    (h₁ : ∀ r, Fintype.card (W r) ≤ c r) (h₂ : ∀ r, c r ≤ Fintype.card (P r))
    {g : ((∀ r, Finset (W r)) × X) → ℝ}
    {s t : (∀ r, Finset (W r)) → (∀ r, Finset (W r))}
    (h : Test g s t) (hg : YesNo g) {s' t' : Rows W P c → Rows W P c}
    (hs : ∀ v, restrict (s' v) = s (restrict v)) (ht : ∀ v, restrict (t' v) = t (restrict v))
    {Q : Table (Rows W P c)} {K : Table X} {d : ℝ}
    (hq : Joint Q) (hk : Joint K) (hδ : Floor Q d) (hd : 0 ≤ d) :
    let G := fun z : Rows W P c × X => g (restrict z.1,z.2)
    d * score (Q ⊗ₖ K) (diff G t') ≤
      (Fintype.card (Rows W P c) : ℝ) * score (Q ⊗ₖ K) (diff G s') :=
  (h.lift _ (fill h₁ h₂) hs ht).estimate (fun _ => hg _) hq hk hδ hd

end Slice

end Monitored.Exclusion
