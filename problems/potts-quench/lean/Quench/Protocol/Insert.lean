module

public import Quench.Protocol.FirstTime

/-!
# Free intervals and marked source terms

Placing the last heat interval after the latest mark makes
iteration at the initial end convenient. Under the trace the two
end intervals recombine into the circular gap at the first mark.
Finite expansion in the source labels then gives precisely the
ordered integrands in the partition function.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {n : ℕ}

theorem circularGap_head (x : Angles (n+1)) :
    circularGap x 0 = firstTime x + postGap x (Fin.last n) := by
  have hh : ∑ j, gaps _ x j = x (Fin.last n) := by
    simp only [gaps_apply,Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc x,Fin.sum_univ_succ (previous x)]
    simp only [previous_zero,previous_succ,zero_add,add_sub_cancel_left]
  simp [circularGap,hh,gaps_apply x 0,previous_zero,postGap,nextTime,firstTime]

theorem circularGap_tail (x : Angles (n+1)) (j : Fin n) :
    circularGap x j.succ = postGap x j.castSucc := by
  simp [circularGap,gaps_apply,previous_succ,postGap,nextTime,j.isLt]
  rfl

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Density H} {X : κ → H →ₗ[ℂ] H}

def marked (ρ : Density H) (x : Angles n) (A : Fin n → H →ₗ[ℂ] H) :=
  chronology (fun j => ρ.heat (postGap x j) * A j)

theorem marked_trace (hρ : ρ.Faithful) (X : κ → H →ₗ[ℂ] H) (l : Fin n → κ)
    (x : Angles n) :
    LinearMap.trace ℂ H (marked ρ x (fun j => X (l j)) * ρ.heat (firstTime x)) =
      wordTrace ρ X l (fun j => circularGap x j) := by
  cases n with
  | zero =>
    simp [wordTrace,marked,chronology_empty,firstTime,hρ.trace_one]
  | succ n =>
    rw [wordTrace,ite_eq_right (Nat.succ_ne_zero _),← chronology_cycle
      (fun j => ρ.heat (circularGap x j)) (fun j => X (l j))]
    have hr (j : Fin n) : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [marked,chronology_last,chronology_last (fun j =>
      ρ.heat (circularGap x (finRotate _ j)) * X (l j))]
    simp only [finRotate_last,hr,circularGap_tail,circularGap_head,ofReal_add,ρ.heat_add]
    rw [LinearMap.trace_mul_comm]
    simp only [mul_assoc]

def future (ρ : Density H) (P : ℝ → H →ₗ[ℂ] H) (x : Angles n) :=
  marked ρ x (fun j => P (x j))

theorem future_cons (ρ : Density H) (P : ℝ → H →ₗ[ℂ] H) (s : ℝ) (x : Angles n) :
    future ρ P (Fin.cons s x) =
      future ρ P x * (ρ.heat (↑(firstTime x - s) : ℂ) * P s) := by
  unfold future marked
  rw [chronology_first]
  simp only [postGap_cons_zero,postGap_cons_succ,Fin.cons_zero,Fin.cons_succ]

variable [Fintype κ]

theorem chronology_distribute (A : Fin n → κ → H →ₗ[ℂ] H) (c : Fin n → κ → ℂ) :
    chronology (fun i => ∑ a, c i a • A i a) =
    ∑ l : Fin n → κ, (∏ i, c i (l i)) • chronology (fun i => A i (l i)) := by
  induction n with
  | zero => simp [chronology_empty]
  | succ n ih =>
    rw [chronology_first,ih (fun i => A i.succ) (fun i => c i.succ),
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => κ)),Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [chronology_first (n := n) _]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_smul_comm,smul_mul_assoc,smul_smul]

def sourceMap (X : κ → H →ₗ[ℂ] H) (c : Profile κ) (t : ℝ) := ∑ a, c t a • X a

theorem future_distribute (ρ : Density H) (X : κ → H →ₗ[ℂ] H) (c : Profile κ)
    (x : Angles n) :
    future ρ (sourceMap X c) x =
      ∑ l : Fin n → κ, insertions c n l x • marked ρ x (fun j => X (l j)) := by
  simp only [future,marked,sourceMap,Finset.mul_sum,mul_smul_comm]
  exact chronology_distribute (fun i a => ρ.heat (postGap x i) * X a) (fun i => c (x i))

open scoped Classical

def residual (ρ : Density H) (P U : ℝ → H →ₗ[ℂ] H) (n : ℕ) (x : Angles n) :=
  if Ordered x then LinearMap.trace ℂ H (future ρ P x * U (firstTime x)) else 0

theorem free_distribute (hρ : ρ.Faithful) (X : κ → H →ₗ[ℂ] H) (c : Profile κ)
    (x : Angles n) :
    residual ρ (sourceMap X c) (fun s => ρ.heat s) n x =
      ∑ l : Fin n → κ, records ρ X n l x * insertions c n l x := by
  by_cases ho : Ordered x
  · simp only [residual,records,ite_eq_left ho,future_distribute,Finset.sum_mul,smul_mul_assoc,
      map_sum,map_smul,marked_trace hρ,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp [residual,records,ho]

end Quench.Protocol
end
