import Gacs.ErasedChannel

/-!
# Passing a one-site entropy inequality to all marginals

Reweight the reference by a density on a statistic. This lift preserves
the divergence of the observed law. Applying the full inequality to a
lift of each marginal gives the hypotheses of the erasure estimate.
-/

noncomputable section

namespace Gacs.Erasure

open Finset

variable {X Y I A : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def lift (f : X → Y) (p q : X → ℝ) (x : X) :=
  q x * (push f p (f x) / push f q (f x))

omit [Fintype Y] in
theorem Valid.lifted {p q : X → ℝ} (h : Valid p q) (f : X → Y) :
    Valid (lift f p q) q := by
  have v := h.pushforward f
  refine ⟨fun x => mul_nonneg (h.right x) (div_nonneg (v.left _) (v.right _)), h.right, ?_⟩
  intro x e
  simp [lift,e]

omit [Fintype Y] in
theorem restore {p q : X → ℝ} (h : Valid p q) (f : X → Y) :
    push f (lift f p q) = push f p := by
  funext y
  have he : push f q y * (push f p y / push f q y) = push f p y := by
    by_cases hz : push f q y = 0
    · simp [hz,(h.pushforward f).ac y hz]
    · exact mul_div_cancel₀ _ hz
  refine Eq.trans ?_ he
  rw [push,show push f q y = ∑ x ∈ univ.filter (fun x => f x = y), q x from rfl,sum_mul]
  refine sum_congr rfl ?_
  intro x hx
  rw [lift,(mem_filter.mp hx).2]
  rfl

theorem lift_kl {p q : X → ℝ} (h : Valid p q) (f : X → Y) :
    kl (lift f p q) q = kl (push f p) (push f q) := by
  rw [kl, ← sum_fiberwise _ f]
  refine sum_congr rfl ?_
  intro y _
  let r := push f p y / push f q y
  have he : push f q y * r = push f p y := by
    by_cases hz : push f q y = 0
    · simp [hz,(h.pushforward f).ac y hz]
    · exact mul_div_cancel₀ _ hz
  calc
    _ = ∑ x ∈ univ.filter (fun x => f x = y), q x * entry r 1 := by
      refine sum_congr rfl ?_
      intro x hx
      rw [lift,(mem_filter.mp hx).2,← homogeneous (h.right x),mul_one]
    _ = push f q y * entry r 1 := (sum_mul _ _ _).symm
    _ = _ := by rw [← homogeneous ((h.pushforward f).right y),he,mul_one]

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem mask_subset (z : A) {S T : Finset I} (h : T ⊆ S) :
    mask z T ∘ mask z S = mask z T := by
  funext x i
  by_cases e : i ∈ T
  · simp [mask,e,h e]
  · simp [mask,e]

theorem marginal {p : (I → A) → ℝ} (z : A) {S T : Finset I} (h : T ⊆ S) :
    push (mask z T) (push (mask z S) p) = push (mask z T) p := by
  rw [← push_comp,mask_subset z h]

theorem info_mono {p q : (I → A) → ℝ} (h : Valid p q) (z : A)
    {S T : Finset I} (ht : T ⊆ S) :
    info z p q T ≤ info z p q S := by
  have hh := process (h.pushforward (mask z S)) (mask z T)
  rw [marginal z ht,marginal z ht] at hh
  exact hh

theorem info_lift {p q : (I → A) → ℝ} (h : Valid p q) (z : A)
    {S T : Finset I} (ht : T ⊆ S) :
    info z (lift (mask z S) p q) q T = info z p q T := by
  have e := congrArg (push (mask z T)) (restore h (mask z S))
  rw [marginal z ht,marginal z ht] at e
  rw [info,info,e]

/-- Only the full reference law occurs in the hypothesis. -/
def Tensorizes (q : (I → A) → ℝ) (z : A) (a : ℝ) :=
  ∀ p, Valid p q → ∑ x, p x = 1 →
    a * kl p q ≤ ∑ i : I, (kl p q - info z p q (univ.erase i))

theorem Tensorizes.factors {p q : (I → A) → ℝ} {z : A} {a : ℝ}
    (H : Tensorizes q z a) (h : Valid p q) (hp : ∑ x, p x = 1) :
    Factors univ (info z p q) a := by
  intro S _
  let f := mask z S
  have hm : ∑ x, lift f p q x = 1 := by
    rw [← push_sum _ f, restore h, push_sum, hp]
  have he := H _ (h.lifted f) hm
  rw [lift_kl h] at he
  change a * info z p q S ≤ ∑ i : I, (info z p q S - info z (lift f p q) q (univ.erase i))
    at he
  refine he.trans ?_
  calc
    _ ≤ ∑ i : I, (info z p q S - info z p q (S.erase i)) := by
      refine sum_le_sum fun i _ => sub_le_sub_left ?_ _
      rw [← info_lift h z (erase_subset i S)]
      exact info_mono (h.lifted f) z (erase_subset_erase i (subset_univ S))
    _ = _ := by
      symm
      refine sum_subset (subset_univ S) ?_
      intro i _ hi
      rw [erase_eq_of_notMem hi,sub_self]

end Gacs.Erasure
