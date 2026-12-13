module

public import Quench.Protocol.HeatBlock

/-!
# Products in chronological order

The earliest factor acts first. A half gap can be moved across
the cut of a circle under the trace, converting a product with
two heated sides per mark to the ordinary one-gap expression.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {n : ℕ}

section
variable {M : Type*} [Monoid M]

def chronology (A : Fin n → M) : M := (List.ofFn A).reverse.prod

theorem chronology_empty (A : Fin 0 → M) : chronology A = 1 := by simp [chronology]

theorem chronology_first (A : Fin (n+1) → M) :
    chronology A = chronology (fun i : Fin n => A i.succ) * A 0 := by
  simp only [chronology,List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_singleton]

theorem chronology_last (A : Fin (n+1) → M) :
    chronology A = A (Fin.last n) * chronology (fun i : Fin n => A i.castSucc) := by
  rw [chronology,List.ofFn_succ']
  simp [chronology]

theorem chronology_slide (P : Fin (n+1) → M) (Q : Fin n → M) :
    chronology (fun j => P j.succ * Q j) * P 0 =
      P (Fin.last n) * chronology (fun j => Q j * P j.castSucc) := by
  induction n with
  | zero => simp [chronology_empty]
  | succ n ih =>
    have hh := ih (fun j => P j.succ) (fun j => Q j.succ)
    simp only [Fin.succ_last,← Fin.castSucc_succ] at hh
    rw [chronology_first,chronology_first (fun j => Q j * P j.castSucc)]
    simp only [Fin.castSucc_zero]
    rw [← mul_assoc,hh,mul_assoc,mul_assoc]

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem chronology_cycle (P Q : Fin n → H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (chronology (fun j => P (finRotate n j) * Q j)) =
    LinearMap.trace ℂ H (chronology (fun j => Q j * P j)) := by
  cases n with
  | zero => simp [chronology_empty]
  | succ n =>
    have hr (j : Fin n) : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [chronology_last,chronology_last (fun j => Q j * P j)]
    simp only [finRotate_last,hr]
    rw [mul_assoc,LinearMap.trace_mul_comm ℂ (P 0),mul_assoc,chronology_slide _ (fun j => Q j.castSucc),
      ← mul_assoc]

theorem TraceBound.chronology {A : Fin n → H →ₗ[ℂ] H} {r C : Fin n → ℝ}
    (h : ∀ j, TraceBound (A j) (r j) (C j)) :
    TraceBound (chronology A) (∑ j, r j) (∏ j, C j) := by
  induction n with
  | zero => simpa [chronology_empty] using (TraceBound.one (H := H))
  | succ n ih =>
    rw [Quench.Protocol.chronology_first,Fin.sum_univ_succ,Fin.prod_univ_succ,
      add_comm (r 0),mul_comm (C 0)]
    exact (ih (A := fun j => A j.succ) (r := fun j => r j.succ)
      (C := fun j => C j.succ) (fun j => h j.succ)).mul (h 0)

theorem chronology_differentiable (A : ℂ → Fin n → H →ₗ[ℂ] H)
    (h : ∀ j (v : ℂ → H), Differentiable ℂ v →
      Differentiable ℂ (fun s => A s j (v s))) {v : ℂ → H} (hv : Differentiable ℂ v) :
    Differentiable ℂ (fun s => chronology (A s) (v s)) := by
  induction n generalizing v with
  | zero => simpa [chronology_empty] using hv
  | succ n ih =>
    simp only [chronology_first,mul_apply_eq_comp]
    exact ih (fun s j => A s j.succ) (fun j => h j.succ) (h 0 v hv)

end Quench.Protocol
end
