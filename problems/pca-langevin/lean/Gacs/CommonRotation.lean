import Gacs.LabelDrive

/-!
# One coupling for an entire family of possible reads

Overlaps of the conditional amplitude vectors suffice. An orthogonal
map for one more column can be obtained by a reflection that fixes
the columns already matched. This gives both directions of a coupling.
-/

noncomputable section
open Finset

namespace Gacs.Feedback

variable {X H : Type*} [Fintype X]

theorem pair_comm (x y : X → ℝ) : pair x y = pair y x := by
  simp [pair,mul_comm]

theorem pair_self (x : X → ℝ) : pair x x = mass x := by
  simp [pair,mass,sq]

theorem pair_sub (x y z : X → ℝ) : pair (x-y) z = pair x z - pair y z := by
  simp [pair,sub_mul,sum_sub_distrib]

def mirror (u : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v := v - (2*pair u v / mass u) • u
  map_add' a b := by
    have h : pair u (a+b) = pair u a + pair u b := by simp [pair,mul_add,sum_add_distrib]
    rw [h,mul_add,add_div,add_smul]
    abel
  map_smul' a v := by
    have h : pair u (a • v) = a * pair u v := by
      simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [h, show 2*(a * pair u v)/mass u = a * (2*pair u v/mass u) by ring,
      mul_smul, ← smul_sub]
    rfl

theorem mirror_apply (u v : X → ℝ) :
    mirror u v = v - (2*pair u v / mass u) • u := rfl

theorem pair_adjust (u v w : X → ℝ) (t : ℝ) :
    pair (v - t • u) w = pair v w - t * pair u w := by
  rw [pair_sub]
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem symmetric_mirror (u v w : X → ℝ) :
    pair v (mirror u w) = pair (mirror u v) w := by
  rw [pair_comm v, mirror_apply, mirror_apply, pair_adjust, pair_adjust, pair_comm w v]
  ring

theorem twice (u v : X → ℝ) : mirror u (mirror u v) = v := by
  by_cases hm : mass u = 0
  · simp [mirror_apply,hm]
  have hp : pair u (mirror u v) = - pair u v := by
    rw [pair_comm, mirror_apply, pair_adjust, pair_self, pair_comm v u]
    field_simp
    ring
  rw [mirror_apply u (mirror u v), hp, mirror_apply, mul_neg, neg_div, neg_smul]
  abel

theorem preserved (u v w : X → ℝ) :
    pair (mirror u v) (mirror u w) = pair v w := by
  rw [symmetric_mirror, twice]

theorem reflects (v w : X → ℝ) (h : pair v v = pair w w) :
    mirror (v-w) v = w := by
  by_cases e : v = w
  · simp [e,mirror_apply]
  have hm : mass (v-w) ≠ 0 := by
    intro hz
    apply e
    funext x
    have hx := single_le_sum (f := fun i => (v-w) i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ x)
    change (v x - w x)^2 ≤ mass (v-w) at hx
    nlinarith
  have he : 2*pair (v-w) v = mass (v-w) := by
    rw [← pair_self, pair_sub, pair_sub, pair_comm v (v-w), pair_comm w (v-w),
      pair_sub, pair_sub, pair_comm w v]
    linarith
  rw [mirror_apply,he,div_self hm,one_smul]
  abel

namespace Coupling

def orthogonal (X : Type*) [Fintype X] : Coupling X where
  fwd := LinearMap.id
  rev := LinearMap.id
  dual _ _ := rfl
  left _ := le_rfl
  right _ := le_rfl

def reflect (c : Coupling X) (u : X → ℝ) : Coupling X where
  fwd := (mirror u).comp c.fwd
  rev := c.rev.comp (mirror u)
  dual v w := (symmetric_mirror u v (c.fwd w)).trans (c.dual _ _)
  left v := by
    change mass (mirror u (c.fwd v)) ≤ _
    rw [← pair_self, preserved, pair_self]
    exact c.left v
  right v := (c.right (mirror u v)).trans_eq (by rw [← pair_self, preserved, pair_self])

theorem extend_gram (a b : H → X → ℝ)
    (h : ∀ i j, pair (a i) (a j) = pair (b i) (b j)) (s : Finset H) :
    ∃ c : Coupling X, (∀ v w, pair (c.fwd v) (c.fwd w) = pair v w) ∧
      (∀ v, c.rev (c.fwd v) = v) ∧ ∀ i ∈ s, c.fwd (a i) = b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨orthogonal X,fun _ _ => rfl, fun _ => rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,iso,inv,hc⟩ := ih
    let u := c.fwd (a i) - b i
    refine ⟨c.reflect u, fun v w => (preserved u (c.fwd v) (c.fwd w)).trans (iso v w),
      fun v => ?_, ?_⟩
    · change c.rev (mirror u (mirror u (c.fwd v))) = v
      rw [twice, inv]
    intro j hj
    change mirror u (c.fwd (a j)) = b j
    rcases mem_insert.mp hj with rfl | hj
    · exact reflects _ _ ((iso _ _).trans (h _ _))
    have hu : pair u (c.fwd (a j)) = 0 := by
      unfold u
      rw [pair_sub,iso,h,hc j hj,sub_self]
    rw [mirror_apply,hu,hc j hj]
    simp

theorem gram [Fintype H] (a b : H → X → ℝ)
    (h : ∀ i j, pair (a i) (a j) = pair (b i) (b j)) :
    ∃ c : Coupling X, ∀ i, c.fwd (a i) = b i ∧ c.rev (b i) = a i := by
  obtain ⟨c,_,hi,hc⟩ := extend_gram a b h univ
  exact ⟨c,fun i => ⟨hc i (mem_univ _), by rw [← hc i (mem_univ _),hi]⟩⟩

end Coupling
end Gacs.Feedback
