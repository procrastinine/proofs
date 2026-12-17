import Kpz.ThermalCurrent.VertexLaurentList
import Kpz.Rows.Commute

/-!
# Interchange on a finite sweep

We pass the same auxiliary intertwiner through each site of a
nonrepeating train. The proof only uses the interchange on one site
and disjointness of the two auxiliary registers.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}


lemma eA1_left (X : PairM α (Fin d)) :
    eA1 β d X = Mixed.left α β (Fin d) X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [eA1_apply,Mixed.left,extend_entry,auxHom_apply,kronecker_apply,Matrix.one_apply]
  rfl

lemma eB1_right (X : PairM β (Fin d)) :
    eB1 α d X = Mixed.right α β (Fin d) X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [eB1_apply,Mixed.right,extend_entry,siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]
  rfl

lemma eA2_left (X : PairM α (Cfg d n)) :
    eA2 β X = Mixed.left α β (Cfg d n) X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [eA2_apply,Mixed.left,extend_entry,auxHom_apply,kronecker_apply,Matrix.one_apply]
  rfl

lemma eB2_right (X : PairM β (Cfg d n)) :
    eB2 α X = Mixed.right α β (Cfg d n) X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [eB2_apply,Mixed.right,extend_entry,siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]
  rfl

def Swaps (M : PairM α β) (U : PairM α γ) (W : PairM β γ) :=
  firstTwo α β γ M * (Mixed.left α β γ U * Mixed.right α β γ W) =
    Mixed.right α β γ W * Mixed.left α β γ U * firstTwo α β γ M

lemma Swaps.sweep {M : PairM α β} {R : Gate α d} {S : Gate β d}
    (h : Swaps M R.R S.R) (l : List (Fin n)) (hl : l.Nodup) :
    Swaps M (R.Ul l) (S.Ul l) := by
  let X := fun j : Fin n => eA2 β (R.Rg j)
  let Y := fun j : Fin n => eB2 α (S.Rg j)
  have hc (i j : Fin n) (hij : i ≠ j) : Commute (X i) (Y j) :=
    commute_eA2_eB2 hij _ _
  have ht (j : Fin n) : SemiconjBy (auxHom (α×β) _ M) (X j * Y j) (Y j * X j) := by
    have he := congrArg (thA j) h
    simp only [X,Y,Gate.Rg,eA2_thA,eB2_thA,eA1_left,eB1_right]
    simpa only [map_mul,firstTwo,thA_aux,SemiconjBy] using he
  have h₁ : eA2 β (R.Ul l) = (l.map X).prod := by
    rw [Gate.Ul,map_list_prod,List.map_map]
    rfl
  have h₂ : eB2 α (S.Ul l) = (l.map Y).prod := by
    rw [Gate.Ul,map_list_prod,List.map_map]
    rfl
  unfold Swaps
  rw [← eA2_left,← eB2_right,h₁,h₂,
    ← list_prod_mul_distrib X Y l hl (fun i _ j _ h => (hc j i h.symm).symm),
    ← list_prod_mul_distrib Y X l hl (fun i _ j _ h => hc i j h)]
  clear hl h₁ h₂
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      ← mul_assoc,(ht i).eq,mul_assoc,ih,← mul_assoc]

variable [NeZero d] (T : Ladder V h) (Q : RationalSquare V) (u : ℝ)

def rung (s : ℕ) (z : ℝ) := (T.register s).gate (u*s+z)

lemma single_unit (s t : ℕ) : (single T Q u s t)ᴴ * single T Q u s t = 1 ∧
    single T Q u s t * (single T Q u s t)ᴴ = 1 :=
  ⟨(T.interchange Q s t (u*s) (u*t)).choose_spec.1,
    (T.interchange Q s t (u*s) (u*t)).choose_spec.2.1⟩

lemma single_gate (s t : ℕ) (z : ℝ) :
    Swaps (single T Q u s t) (rung T u s z).R (rung T u t z).R := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ
    (Equiv.prodAssoc (T.Carrier s) (T.Carrier t) (Fin d))).injective
  have he := (T.interchange Q s t (u*s) (u*t)).choose_spec.2.2.2 z
  simp only [map_mul,rung,Quadratic.gate,map_smul,as_first,as_left,as_right,
    Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,single,he]
  rw [smul_comm]

lemma single_sweep (s t : ℕ) (z : ℝ) (l : List (Fin n)) (hl : l.Nodup) :
    Swaps (single T Q u s t) ((rung T u s z).Ul l) ((rung T u t z).Ul l) :=
  (single_gate T Q u s t z).sweep l hl

end Laurent
end Kpz.ThermalCurrent
