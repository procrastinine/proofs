import Kpz.ThermalRegister.TraceGate
import Kpz.ThermalRegister.PhysicalScale

/-!
# A commutator bound independent of the number of registers

Measure the failure of the adjoint and forward gates to commute on
two distinct physical sites. In a stack all cross terms on disjoint
registers commute exactly. Unitarity therefore gives a sum of errors
with coefficient one, even when the gates are different.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalVertex Kpz.ThermalRegister.Response Kpz.ThermalRegister.Response.ResponsePair

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

lemma stack_commutator {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℂ) (had : Commute A D) (hbc : Commute B C)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1) (hd : ‖D‖ = 1) :
    ‖adM (A*B) (D*C)‖ ≤ ‖adM A C‖ + ‖adM B D‖ := by
  have h : adM (A*B) (D*C) = D * adM A C * B + A * adM B D * C := by
    simp only [ad_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D A,← had.eq,Matrix.mul_assoc,← hbc.eq]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  have aux (L X Y : Matrix ι ι ℂ) (hl : ‖L‖ = 1) (hy : ‖Y‖ = 1) :
      ‖L*X*Y‖ ≤ ‖X‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [hy,mul_one]
    exact (norm_mul_le _ _).trans_eq (by rw [hl,one_mul])
  exact add_le_add (aux _ _ _ hd hb) (aux _ _ _ ha hc)

/-- Two-site operator norm with the same register and disjoint physical inputs. -/
def crossNorm (R : Gate α d) :=
  ‖adM (R.Rg (0 : Fin 2))ᴴ (R.Rg (1 : Fin 2))‖

lemma crossNorm_nonneg (R : Gate α d) : 0 ≤ crossNorm R := norm_nonneg _

variable [NeZero d]

lemma EntryControl.cross (h : EntryControl R ε) :
    crossNorm R ≤ FreshGate.loss (Fin d × Fin d) ε := by
  rw [crossNorm,Gate.Rg,Gate.Rg,← thA_conjTranspose,both_eq R.Rᴴ R.R (by decide)]
  refine (both_norm _ _ (a:=ε) (fun p => h _ _ _ _)).trans_eq ?_
  simp only [FreshGate.loss,Index,Fintype.card_prod,Nat.cast_mul,pow_two]

variable [Nonempty α] [Nonempty γ]

lemma entry_of_cross (R : Gate α d) : EntryControl R (crossNorm R) := by
  intro i j k l
  rw [crossNorm,Gate.Rg,Gate.Rg,← thA_conjTranspose,← ad_apply,← pair_entry]
  exact norm_entry _ _ _

lemma crossNorm_stack (R : Gate α d) (S : Gate γ d) :
    crossNorm (R.stack S) ≤ crossNorm R + crossNorm S := by
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have h₀ := left_unit (γ:=γ) (R.Rg_unitary i).1
  have h₁ := right_unit (α:=α) (S.Rg_unitary i).1
  have ha : Commute (eA2 γ (R.Rg i))ᴴ (eB2 α (S.Rg j)) := by
    rw [← eA2_conjTranspose,Gate.Rg,← thA_conjTranspose]
    exact comm_eA2_eB2 (show i ≠ j by decide) _ _
  have hb : Commute (eB2 α (S.Rg i))ᴴ (eA2 γ (R.Rg j)) := by
    rw [← eB2_conjTranspose,Gate.Rg,← thA_conjTranspose]
    exact (comm_eA2_eB2 (show j ≠ i by decide) _ _).symm
  have hx := stack_commutator _ _ _ _ ha hb
    ((Matrix.l2_opNorm_conjTranspose _).trans (norm_unitary h₀))
    ((Matrix.l2_opNorm_conjTranspose _).trans (norm_unitary h₁))
    (norm_unitary (left_unit (R.Rg_unitary j).1)) (norm_unitary (right_unit (S.Rg_unitary j).1))
  rw [crossNorm,Gate.stack_Rg,Gate.stack_Rg,conjTranspose_mul]
  apply hx.trans
  simp only [ad_apply,← eA2_conjTranspose,← eB2_conjTranspose,← map_mul,← map_sub]
  exact add_le_add (norm_eA2 _ _) (norm_eB2 _ _)

lemma crossNorm_pow (R : Gate α d) (j : ℕ) :
    crossNorm (R.pow j) ≤ j * crossNorm R := by
  induction j with
  | zero =>
    have h (i : Fin 2) : (Gate.unitGate d).Rg i = 1 := map_one (thA i)
    change crossNorm (Gate.unitGate d) ≤ _
    rw [crossNorm,h,h,conjTranspose_one,ad_apply,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ j ih =>
    refine (crossNorm_stack R (R.pow j)).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ih le_rfl

omit [NeZero d] [Nonempty α] in
lemma EntryControl.mono {ε' : ℝ} (h : EntryControl R ε) (he : ε ≤ ε') :
    EntryControl R ε' := fun _ _ _ _ => (h _ _ _ _).trans he

theorem EntryControl.pow (h : EntryControl R ε) (j : ℕ) :
    EntryControl (R.pow j) (j * FreshGate.loss (Fin d × Fin d) ε) :=
  (entry_of_cross _).mono ((crossNorm_pow R j).trans
    (mul_le_mul_of_nonneg_left h.cross (Nat.cast_nonneg _)))

end Kpz.ThermalTransport.Auxiliary
