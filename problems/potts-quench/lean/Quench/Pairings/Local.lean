module

public import Quench.Pairings.SwapPhase

/-!
# The two loop weights and the local arrow action
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}
variable {A : Matching n} {i k : Fin (2*n)} {y z : Arrows n}

theorem factor_cos (c : ℝ) (b : Bit) :
    factor c (sign b) + factor c (-sign b) = ↑(2 * Real.cos (Real.pi*c) : ℝ) := by
  have he : factor c 1 + factor c (-1) = ↑(2 * Real.cos (Real.pi*c) : ℝ) := by
    rw [factor,factor]
    push_cast
    rw [mul_one,mul_neg,mul_one,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  rcases bit b with rfl|rfl
  · rwa [sign_zero]
  rw [sign_one,neg_neg,add_comm]
  exact he

theorem factor_loop (c x : ℝ) (b : Bit) :
    factor c x + factor c (x+2*sign b) =
      ↑(2 * Real.cos (Real.pi*c) : ℝ) * factor c (x+sign b) := by
  rw [← factor_cos c b,add_mul,← factor_add,← factor_add,
    show sign b + (x+sign b) = x+2*sign b by ring,
    show -sign b + (x+sign b) = x by ring,add_comm]

variable [NeZero n]

def contribution (p : State n) (i : Fin (2*n)) (c : ℝ) (y : Half n) : ℂ :=
  (wt p i c : ℂ) * v (step p i).1 (step p i).2 c y

theorem contribution_eq (p : State n) (i : Fin (2*n)) (c : ℝ) (y : Half n) :
    contribution p i c y = (wt p i c : ℂ) *
      v (join p.1 i) (nextCut p.1 p.2 i) c y := by
  rw [contribution,step,v_canon]

variable {u w : Half n}

theorem contribution_same (p : State n) (c : ℝ)
    (he : bits u.val (prev i) = bits u.val i) : contribution p i c u = 0 := by
  have hf : ¬fits (join p.1 i) u.val := by
    intro h
    have hn := h i
    rw [join_right] at hn
    exact hn he
  rw [contribution_eq,v,ite_eq_right hf,mul_zero]

private theorem paired (ha : A.pair i = prev i) (k : Fin (2*n)) (c : ℝ)
    (hs : Exchanged u.val w.val i) (hu : bits u.val (prev i) ≠ bits u.val i) :
    contribution (A,k) i c u = v A k c u + weight i u.val c * v A k c w := by
  rw [contribution_eq]
  simp only [wt,nextCut,ha,ite_true,join_self A i ha]
  by_cases hf : fits A u.val
  · have hf' := hf.swap hs ha
    simp only [v,hf,hf',ite_true]
    rw [hs.compensate hu]
    by_cases hk : k=i
    · simp only [hk,ite_true,flux_next]
      exact (factor_loop c _ _).symm
    simp [hk,two_mul]
  have hw : ¬fits A w.val := fun h => hf (h.swap hs.symm ha)
  simp [v,hf,hw]

private theorem reconnected (ha : A.pair i ≠ prev i) (k : Fin (2*n)) (c : ℝ)
    (hs : Exchanged u.val w.val i) (hu : bits u.val (prev i) ≠ bits u.val i) :
    contribution (A,k) i c u = v A k c u + weight i u.val c * v A k c w := by
  obtain ⟨hf,hx⟩ := orientation hs hu ha
  rw [contribution_eq]
  simp only [wt,ite_eq_right ha,Complex.ofReal_one,one_mul]
  by_cases h : fits A u.val
  · have hw : ¬fits A w.val := fun hw => hx ⟨h,hw⟩
    simp [v,hf,h,hw,h.flux_nextCut ha]
  by_cases hw : fits A w.val
  · simp only [v,hf,h,hw,false_or,ite_true,ite_false,zero_add]
    exact (hs.slide hu hw ha c).symm
  simp [v,hf,h,hw]

theorem contribution_swap (p : State n) (c : ℝ)
    (hs : Exchanged u.val w.val i) (hu : bits u.val (prev i) ≠ bits u.val i) :
    contribution p i c u = v p.1 p.2 c u + weight i u.val c * v p.1 p.2 c w := by
  by_cases ha : p.1.pair i = prev i
  · exact paired ha _ _ hs hu
  exact reconnected ha _ _ hs hu

end Quench.Bethe.Pairings
end
