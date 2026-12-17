import Kpz.YangianCorrected.ProjectedLabels

/-!
# Independence of the compressed product from the order of the shifts
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric
variable {ι B : Type*} [Ring B] [Algebra ℂ B]
variable {p : ι → ι → B} {f : ι → ℂ → B} {e : B}

def ordered (f : ι → ℂ → B) (l : List ι) (v : List ℂ) :=
  (List.zipWith f l v).prod

omit [Algebra ℂ B] in
lemma ordered_cons (i : ι) (l : List ι) (c : ℂ) (v : List ℂ) :
    ordered f (i::l) (c::v) = f i c * ordered f l v := rfl

namespace Exchange

variable (h : Exchange p f e) {i j : ι} {L : B}
include h

lemma untouched {l : List ι} (hi : i ∉ l) (hj : j ∉ l) (v : List ℂ) :
    Commute (p i j) (ordered f l v) := by
  induction l generalizing v with
  | nil => exact Commute.one_right _
  | cons x l ih =>
    cases v with
    | nil => exact Commute.one_right _
    | cons c v =>
      simp only [List.mem_cons,not_or] at hi hj
      exact (h.apart i j x (Ne.symm hi.1) (Ne.symm hj.1) c).mul_right (ih hi.2 hj.2 v)

theorem permute {v w : List ℂ} (hv : v.Perm w) {l : List ι}
    (hl : l.Nodup) (hn : v.length = l.length)
    (hf : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → L*p i j = L) :
    L * ordered f l v * e = L * ordered f l w * e := by
  induction hv generalizing L l with
  | nil => rfl
  | cons c hv ih =>
    cases l with
    | nil => simp at hn
    | cons i l =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      rw [ordered_cons,ordered_cons,← mul_assoc L,← mul_assoc L]
      refine ih hl (Nat.succ.inj hn) ?_
      intro j hj k hk he
      have h₁ : i ≠ j := fun e => hi (e.symm ▸ hj)
      have h₂ : i ≠ k := fun e => hi (e.symm ▸ hk)
      rw [mul_assoc,← (h.apart j k i h₁ h₂ c).eq,← mul_assoc,hf _ (by simp [hj]) _ (by simp [hk]) he]
  | swap c d v =>
    cases l with
    | nil => simp at hn
    | cons i l =>
      cases l with
      | nil => simp at hn
      | cons j l =>
        obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
        obtain ⟨hj,_⟩ := List.nodup_cons.mp hl
        simp only [List.mem_cons,not_or] at hi
        have h₁ := hf i (by simp) j (by simp) hi.1
        have h₂ : p i j * (ordered f l v * e) = ordered f l v * e := by
          rw [← mul_assoc,(h.untouched hi.2 hj v).eq,mul_assoc,h.right i j hi.1]
        simpa only [ordered_cons,mul_assoc] using h.interchange hi.1 h₁ h₂ d c
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hl hn hf).trans (ih₂ hl (h₁.length_eq.symm.trans hn) hf)

theorem projected {v w : List ℂ} (hv : v.Perm w) {l : List ι}
    (hl : l.Nodup) (hn : v.length = l.length) :
    e * ordered f l v * e = e * ordered f l w * e :=
  h.permute hv hl hn fun i _ j _ => h.left i j

end Exchange
omit [Algebra ℂ B] in
theorem ordered_map (l : List ι) (c : ι → ℂ) :
    ordered f l (l.map c) = (l.map fun i => f i (c i)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,ordered_cons,ih,List.map_cons,List.prod_cons]

variable {s : ℕ}

def product (f : Fin s → ℂ → B) (c : Fin s → ℂ) :=
  (List.ofFn fun i => f i (c i)).prod

theorem Exchange.reorder {p : Fin s → Fin s → B} {f : Fin s → ℂ → B} (h : Exchange p f e)
    (c : Fin s → ℂ) (σ : Equiv.Perm (Fin s)) :
    e * product f (c ∘ σ) * e = e * product f c * e := by
  have ht := h.projected (σ.ofFn_comp_perm c) (List.nodup_finRange s) (by simp)
  simp only [product,List.ofFn_eq_map,ordered_map] at ht ⊢
  exact ht

end Kpz.Yangian.Corrected.Symmetric
