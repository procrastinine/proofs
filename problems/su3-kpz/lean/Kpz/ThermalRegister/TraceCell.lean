import Kpz.ThermalRegister.TraceStack
import Kpz.ThermalRegister.CellPlacement

/-!
# Entry control under physical blocking

A cell has m sites. In the commutator on two cells each of the
m² pairs of physical sites contributes once. There is no loss from
the dimension of a blocked physical space in this estimate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalVertex Kpz.ThermalRegister.Response Kpz.ThermalRegister.Response.ResponsePair
open Kpz.Yangian.Cells

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] [Nonempty α]

lemma row_derivation (R : Gate α d) (X : Joint α d n) (L : List (Fin n)) {a : ℝ}
    (h : ∀ i ∈ L, ‖adM X (R.Rg i)‖ ≤ a) :
    ‖adM X (R.Ul L)‖ ≤ L.length * a := by
  induction L with
  | nil => simp [Gate.Ul_nil,ad_apply]
  | cons i L ih =>
    rw [Gate.Ul_cons,ad_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((L.length:ℝ)*a)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_unitary (R.Ul_unitary L).1,mul_one]
      exact h i List.mem_cons_self
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_unitary (R.Rg_unitary i).1,one_mul]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

omit [NeZero d] [Nonempty α] in
lemma norm_exchange (X Y : Mat α) : ‖adM X Y‖ = ‖adM Y X‖ :=
  norm_sub_rev _ _

theorem EntryControl.disjoint_rows (h : EntryControl R ε) (L M : List (Fin n))
    (hd : ∀ i ∈ L, ∀ j ∈ M, i ≠ j) :
    ‖adM (R.Ul L)ᴴ (R.Ul M)‖ ≤
      M.length * (L.length * FreshGate.loss (Fin d × Fin d) ε) := by
  apply row_derivation
  intro j hj
  rw [norm_exchange,dagger_row,← show L.reverse.length = L.length from List.length_reverse]
  apply row_derivation
  intro i hi
  rw [norm_exchange,Gate.Rg,Gate.Rg,Gate.dagger_R,
    both_eq R.Rᴴ R.R (hd i (List.mem_reverse.mp hi) j hj)]
  refine (both_norm _ _ (a:=ε) (fun p => h _ _ _ _)).trans_eq ?_
  simp only [FreshGate.loss,Index,Fintype.card_prod,Nat.cast_mul,pow_two]

variable {m : ℕ}

lemma cell_prefix (R : Gate α d) (p : Fin 2) :
    inCell p (R.Ug (r:=m)) = R.Pk (m*p.val) m := by
  have h := place_prefix R p (le_refl m)
  rw [R.Uk_eq_Ug,Nat.add_comm,R.Uk_add] at h
  have h' := congrArg (fun X => X * (R.Uk (r:=m*2) (m*p.val))ᴴ) h
  simp only [Matrix.mul_assoc,(R.Uk_unitary _).2,Matrix.mul_one] at h'
  exact h'.symm

lemma cell_prefix_list (R : Gate α d) (p : Fin 2) :
    (cellGate R m).Rg p =
      Cells.extend α (cellMap d m 2).toAlgHom
        (R.Ul (lr (m*2) (m*p.val) m).reverse) := by
  rw [← pk_list,← cell_prefix,cellMap_inCell]
  rfl

theorem EntryControl.cell (h : EntryControl R ε) (m : ℕ) :
    EntryControl (cellGate R m)
      (m * (m * FreshGate.loss (Fin d × Fin d) ε)) := by
  apply (entry_of_cross _).mono
  let L := (lr (m*2) (m*(0 : Fin 2).val) m).reverse
  let M := (lr (m*2) (m*(1 : Fin 2).val) m).reverse
  have hL : L.length = m := by unfold L; rw [List.length_reverse,lr_length _ (by simp; omega)]
  have hM : M.length = m := by unfold M; rw [List.length_reverse,lr_length _ (by simp; omega)]
  have he : ∀ i ∈ L, ∀ j ∈ M, i ≠ j := by
    intro i hi j hj hij
    have h₀ := (lr_mem _ i (List.mem_reverse.mp hi)).2
    have h₁ := (lr_mem _ j (List.mem_reverse.mp hj)).1
    rw [hij] at h₀
    simp at h₀ h₁
    omega
  have hd := h.disjoint_rows L M he
  rw [hL,hM] at hd
  let f : Joint α d (m*2) →⋆ₐ[ℂ] Joint α (d^m) 2 :=
    { Cells.extend α (cellMap d m 2).toAlgHom with
      map_star' := fun _ => Cells.extend_star _ (fun _ => cellMap_star _) _ }
  have hf (p : Fin 2) : (cellGate R m).Rg p =
      f (R.Ul (lr (m*2) (m*p.val) m).reverse) := cell_prefix_list R p
  have hg (X : Joint α d (m*2)) : f Xᴴ = (f X)ᴴ := map_star f X
  rw [crossNorm,hf,hf,← hg,ad_apply,← map_mul,← map_mul,← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le f _).trans hd

end Kpz.ThermalTransport.Auxiliary
