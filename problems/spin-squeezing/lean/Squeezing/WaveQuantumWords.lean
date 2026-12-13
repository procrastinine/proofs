module

public import Squeezing.WaveQuantumLadder

@[expose] public section

/-!
# Moving a word of fields through a perturbation
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


variable {T : Type*} [Ring T] {p : T → ℝ} {X Y B : ℝ} {V : T} {good : T → Prop}

theorem push_word (hp : ∀ a b, p (a+b) ≤ p a+p b) (xs ys : List T)
    (hx : ∀ a ∈ xs, good a) (hy : ∀ a ∈ ys, good a)
    (h : ∀ us vs : List T, us.length+vs.length = xs.length+ys.length →
      (∀ a ∈ us, good a) → (∀ a ∈ vs, good a) →
      p (nested us V*vs.prod) ≤ B*X^us.length*Y^vs.length) :
    p (xs.prod*V*ys.prod) ≤ B*(X+Y)^xs.length*Y^ys.length := by
  induction xs using List.reverseRecOn generalizing V B ys with
  | nil =>
    simpa [nested] using h [] ys rfl (by simp) hy
  | append_singleton xs a ih =>
    have ha : good a := hx _ (by simp)
    have hxs : ∀ b ∈ xs, good b := fun b hb => hx b (by simp [hb])
    have hys : ∀ b ∈ a::ys, good b := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      exact hy b hb
    have ht : (xs++[a]).prod*V*ys.prod =
        xs.prod*V*(a::ys).prod + xs.prod*bracket a V*ys.prod := by
      simp only [List.prod_append,List.prod_nil,List.prod_cons,mul_one,bracket,mul_sub,sub_mul,
        mul_assoc]
      abel
    rw [ht,List.length_append,List.length_singleton]
    apply (hp _ _).trans
    have hf := ih (V:=V) (B:=B) (a::ys) hxs hys (fun us vs huv hu hv =>
      h us vs (by simp at huv ⊢; omega) hu hv)
    have hg := ih (V:=bracket a V) (B:=B*X) ys hxs hy (by
      intro us vs huv hu hv
      have he : ∀ b ∈ a::us, good b := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha
        exact hu b hb
      have hh := h (a::us) vs (by simp; omega) he hv
      rw [nested,List.length_cons,pow_succ'] at hh
      exact hh.trans (le_of_eq (by ring)))
    apply (add_le_add hf hg).trans
    rw [List.length_cons]
    exact le_of_eq (by ring)

/-- The empty subset cancels in the commutator. In particular this
inequality imposes no bound on the perturbation without a commutator. -/
theorem commutator_word_aux (h0 : p 0 = 0) (hp : ∀ a b, p (a+b) ≤ p a+p b)
    (xs ys : List T) (hx : ∀ a ∈ xs, good a) (hy : ∀ a ∈ ys, good a)
    (h : ∀ us vs : List T, 0 < us.length → us.length+vs.length = xs.length+ys.length →
      (∀ a ∈ us, good a) → (∀ a ∈ vs, good a) →
      p (nested us V*vs.prod) ≤ B*X^us.length*Y^vs.length) :
    p (bracket xs.prod V*ys.prod) ≤ B*((X+Y)^xs.length-Y^xs.length)*Y^ys.length := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => simp [bracket,h0]
  | append_singleton xs a ih =>
    have ha : good a := hx _ (by simp)
    have hxs : ∀ b ∈ xs, good b := fun b hb => hx b (by simp [hb])
    have hys : ∀ b ∈ a::ys, good b := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      exact hy b hb
    have ht : bracket (xs++[a]).prod V*ys.prod =
        bracket xs.prod V*(a::ys).prod + xs.prod*bracket a V*ys.prod := by
      simp only [List.prod_append,List.prod_nil,List.prod_cons,mul_one,bracket,mul_sub,sub_mul,
        mul_assoc]
      abel
    rw [ht,List.length_append,List.length_singleton]
    apply (hp _ _).trans
    have hf := ih (a::ys) hxs hys (fun us vs hu0 huv hu hv =>
      h us vs hu0 (by simp at huv ⊢; omega) hu hv)
    have hg := push_word (V:=bracket a V) (B:=B*X) (X:=X) (Y:=Y) hp xs ys hxs hy (by
      intro us vs huv hu hv
      have he : ∀ b ∈ a::us, good b := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha
        exact hu b hb
      have hh := h (a::us) vs (by simp) (by simp; omega) he hv
      rw [nested,List.length_cons,pow_succ'] at hh
      exact hh.trans (le_of_eq (by ring)))
    apply (add_le_add hf hg).trans
    rw [List.length_cons]
    exact le_of_eq (by ring)

theorem commutator_word (h0 : p 0 = 0) (hp : ∀ a b, p (a+b) ≤ p a+p b)
    (xs : List T) (hx : ∀ a ∈ xs, good a)
    (h : ∀ us vs : List T, 0 < us.length → us.length+vs.length = xs.length →
      (∀ a ∈ us, good a) → (∀ a ∈ vs, good a) →
      p (nested us V*vs.prod) ≤ B*X^us.length*Y^vs.length) :
    p (bracket xs.prod V) ≤ B*((X+Y)^xs.length-Y^xs.length) := by
  simpa only [List.prod_nil,List.length_nil,pow_zero,mul_one] using
    commutator_word_aux h0 hp xs [] hx (by simp) h

end Squeezing.WaveQuantum
