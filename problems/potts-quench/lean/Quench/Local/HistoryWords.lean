module

public import Quench.Local.TransferContraction

/-!
# Which interactions are invisible outside a set of marks?

The test for a single changed bond is saturation of a two-bond matrix
element. The test for order independence uses two marks. Density
both detects a nonzero commutator and justifies a common projection.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open InnerProductSpace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

/-- The partition ratio for a single inserted bond has been divided out. -/
theorem ratio_fixed (B : Op) (v : H) (hv : inner ℂ v v = 1)
    (hn : inner ℂ v (B v) = 1) :
    inner ℂ v ((star B * B) v) = 1 ↔ B v = v := by
  rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have ht : inner ℂ (B v) v = 1 := by rw [← inner_conj_symm, hn, map_one]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h, ht, hn, hv, sub_self]
  · intro h
    rw [h, hv]

omit [CompleteSpace H] in
theorem simple_fixed (B T : Op) (v : H) (ht : T v = v)
    (hs : ∀ w : H, T w = w → w = inner ℂ v w • v)
    (hc : Commute B T) (hn : inner ℂ v (B v) = 1) : B v = v := by
  have h : T (B v) = B v := by
    rw [← mul_apply_eq_comp, hc.eq.symm, mul_apply_eq_comp, ht]
  calc
    B v = inner ℂ v (B v) • v := hs _ h
    _ = v := by rw [hn, one_smul]

theorem fixed_projection (B : Op) (v : H) (hv : inner ℂ v v = 1)
    (hb : B v = v) (ha : star B v = v) :
    let P := rankOne ℂ v v
    P * P = P ∧ P * B = P ∧ B * P = P := by
  dsimp only
  rw [star_eq_adjoint] at ha
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mul_apply_eq_comp, rankOne_apply, inner_smul_right, hv, mul_one]
  · ext x
    simp only [mul_apply_eq_comp, rankOne_apply, ← adjoint_inner_left B, ha]
  · ext x
    simp [rankOne_apply, hb]

omit [CompleteSpace H]

theorem dense_detects {S : Set H} (hd : Dense S) {v w : H}
    (h : ∀ x ∈ S, inner ℂ x v = inner ℂ x w) : v = w := by
  have hc : IsClosed {x : H | inner ℂ x v = inner ℂ x w} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have he : inner ℂ (v - w) v = inner ℂ (v - w) w := closure_minimal (fun x hx => h x hx) hc (hd (v - w))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((inner_sub_right ..).trans (sub_eq_zero.mpr he)))

theorem two_marks {S : Set H} (hd : Dense S) (A B : Op) :
    (∀ x ∈ S, ∀ y ∈ S, inner ℂ x (A y) = inner ℂ x (B y)) ↔ A = B := by
  refine ⟨fun h => ?_, fun h _ _ _ _ => by rw [h]⟩
  ext y
  refine closure_minimal ?_ (isClosed_eq A.continuous B.continuous) (hd y)
  exact fun z hz => dense_detects hd fun x hx => h x hx z hz

/-- Equivalence for all permutations at all spacings, tested on histories
of two individual marked sites. -/
theorem two_marks_order {D : Type*} {S : Set H} (hd : Dense S) (B : D → Op) :
    (∀ d e, ∀ x ∈ S, ∀ y ∈ S,
      inner ℂ x (B d (B e y)) = inner ℂ x (B e (B d y))) ↔
    ∀ l k : List D, l.Perm k → gap B l = gap B k := by
  rw [← commute_iff_reorder]
  refine forall_congr' fun d => forall_congr' fun e => ?_
  exact two_marks hd (B d * B e) (B e * B d)

end Quench.LocalQuench
end
