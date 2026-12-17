import Kpz.ThermalRegister.CutConjugate

/-!
# A moving cut and the two-end Hamiltonian

One may place an auxiliary spin at any cut by transporting its
entrance perturbation from the left. This is equivalent to transporting
the exit perturbation from the right. For a stack, sweeping the two
registers in opposite directions separates them completely.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

def cut (n k : ℕ) : Joint α d (n+1) :=
  turnBy (R.Uk k) (free η α n + T.C n false)

lemma cut_herm (n k : ℕ) : (T.cut n k)ᴴ = T.cut n k := by
  rw [cut,← turnBy_star,(T.local_term n false).hermitian]

lemma cut_move [Nonempty α] (n k l : ℕ) :
    turnBy (R.Pk k l) (T.cut n k) = T.cut n (k+l) := by
  rw [cut,turnBy_comp,← R.Uk_add,cut]

lemma cut_final (n : ℕ) : T.cut n (n+1) = free η α n + T.C n true := by
  rw [cut,R.Uk_eq_Ug]
  exact turnBy_move R.Ug_unitary.2 (T.slide n)

variable [Nonempty α] [Nonempty γ]

lemma cut_outgoing (hk : k ≤ n+1) :
    turnBy (tailRow R k) (T.cut n k) = free η α n + T.C n true := by
  rw [cut,turnBy_comp,tail_mul R hk]
  exact turnBy_move R.Ug_unitary.2 (T.slide n)

omit [Nonempty α] in
lemma cut_incoming (n k : ℕ) : turnBy (R.Uk k)ᴴ (T.cut n k) = free η α n + T.C n false :=
  turnBy_remove (R.Uk_unitary _).1 _

lemma cut_from_right (hk : k ≤ n+1) :
    T.cut n k = turnBy (tailRow R k)ᴴ (free η α n + T.C n true) := by
  rw [← T.cut_outgoing hk,turnBy_remove (tail_unit _ _).1]

def opposite (n : ℕ) : Joint (α × γ) d (n+1) :=
  free η (α × γ) n + eA2 γ (T.C n true) + eB2 α (W.C n false)

omit [Nonempty α] [Nonempty γ] in
lemma opposite_herm (n : ℕ) : (T.opposite W n)ᴴ = T.opposite W n := by
  rw [opposite,conjTranspose_add,conjTranspose_add,free_herm,← eA2_conjTranspose,
    ← eB2_conjTranspose,(T.local_term _ _).herm,(W.local_term _ _).herm]

lemma opposite_slide (n : ℕ) :
    SemiconjBy (eA2 γ R.Ug) (free η (α × γ) n + (T.combine W).C n false)
      (T.opposite W n) := by
  have he := ((T.slide n).map (eA2 γ)).add_right ((W.local_term n false).site.first R)
  rw [opposite,add_assoc]
  simp only [map_add,free,eA2_site,add_assoc] at he
  exact he

lemma cut_opposite (hk : k ≤ n+1) :
    turnBy (eA2 γ (tailRow R k))
      (turnBy (eB2 α (S.Uk k))ᴴ ((T.combine W).cut n k)) = T.opposite W n := by
  rw [cut,head_stack,← turnBy_comp,turnBy_remove (right_unit (S.Uk_unitary k).1),
    turnBy_comp,← map_mul,tail_mul R hk]
  exact turnBy_move (mul_eq_one_comm.mp (left_unit R.Ug_unitary.1)) (T.opposite_slide W n)

omit [Nonempty α] in
lemma right_unroll (R : Gate α d) (S : Gate γ d) (k : ℕ) (X : Joint γ d n) :
    turnBy (eA2 γ (tailRow R k)) (turnBy (eB2 α (S.Uk k))ᴴ (includeRight R k X)) =
      eB2 α (turnBy (S.Uk k)ᴴ X) := by
  have he := tail_head (n:=n) R S k
  have ht : Commute (eA2 γ (tailRow R k : Joint α d n)) (eB2 α (S.Uk k))ᴴ := by
    have hu := right_unit (α:=α) (S.Uk_unitary (r:=n) k).1
    have hr := mul_eq_one_comm.mp hu
    rw [commute_iff_eq]
    calc
      _ = (eB2 α (S.Uk k))ᴴ * (eB2 α (S.Uk k) * eA2 γ (tailRow R k)) *
          (eB2 α (S.Uk k))ᴴ := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
      _ = _ := by rw [← he.eq,Matrix.mul_assoc,Matrix.mul_assoc,hr,Matrix.mul_one]
  rw [turnBy_comm ht,includeRight_apply,turnBy_restore
    (mul_eq_one_comm.mp (left_unit (tail_unit _ _).1)),← eB2_conjTranspose,turnBy_right]

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma left_unroll (R : Gate α d) (S : Gate γ d) (k : ℕ) (X : Joint α d n) :
    turnBy (eA2 γ (tailRow R k)) (turnBy (eB2 α (S.Uk k))ᴴ (includeLeft S k X)) =
      eA2 γ (turnBy (tailRow R k) X) := by
  rw [includeLeft_apply,turnBy_remove (right_unit (S.Uk_unitary k).1),turnBy_left]

lemma gibbs_opposite (hk : k ≤ n+1) (β : ℝ) (X : Joint (α × γ) d (n+1)) :
    gibbs ((T.combine W).cut n k) β X = gibbs (T.opposite W n) β
      (turnBy (eA2 γ (tailRow R k)) (turnBy (eB2 α (S.Uk k))ᴴ X)) := by
  have hu : ((eB2 α (S.Uk (r:=n+1) k))ᴴ)ᴴ * (eB2 α (S.Uk k))ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (right_unit (S.Uk_unitary _).1)
  rw [turnBy_gibbs hu,turnBy_gibbs (left_unit (γ:=γ) (tail_unit R k).1),T.cut_opposite W hk]

lemma gibbs_right (hk : k ≤ n+1) (β : ℝ) (X : Joint γ d (n+1)) :
    gibbs ((T.combine W).cut n k) β (includeRight R k X) =
      gibbs (T.opposite W n) β (eB2 α (turnBy (S.Uk k)ᴴ X)) := by
  rw [gibbs_opposite T W hk,right_unroll]

lemma gibbs_left (hk : k ≤ n+1) (β : ℝ) (X : Joint α d (n+1)) :
    gibbs ((T.combine W).cut n k) β (includeLeft S k X) =
      gibbs (T.opposite W n) β (eA2 γ (turnBy (tailRow R k) X)) := by
  rw [gibbs_opposite T W hk,left_unroll]

end Train
end Kpz.ThermalTransport
