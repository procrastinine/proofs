import Kpz.ThermalCurrent.VertexRootHighest

/-!
# Lowering the highest eigenspaces

Fix one Cartan generator. The descendants of its eigenspace among
the highest matrices are closed under the whole joint action.
Whenever that eigenspace is nonzero, irreducibility forces these
descendants to generate the entire summand.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

inductive Descendant (P : PairSpectrum V B F) (k : F) (R : RootBasis V I J)
    (hV : V.cT ≠ 0) (a : I) (z : ℂ) : PairM (Fin d) α → Prop
  | start {X} : X ∈ highest P k R hV → lift B hV (R.H a) * X = z • X → Descendant P k R hV a z X
  | zero : Descendant P k R hV a z 0
  | add {X Y} : Descendant P k R hV a z X → Descendant P k R hV a z Y →
      Descendant P k R hV a z (X+Y)
  | smul (c : ℂ) {X} : Descendant P k R hV a z X → Descendant P k R hV a z (c • X)
  | lower (j : J) {X} : Descendant P k R hV a z X →
      Descendant P k R hV a z (lift B hV (R.F j) * X)

namespace Descendant

variable {k : F} {hV : V.cT ≠ 0} {a : I} {z : ℂ} {X : PairM (Fin d) α}

def space (P : PairSpectrum V B F) (k : F) (R : RootBasis V I J)
    (hV : V.cT ≠ 0) (a : I) (z : ℂ) : Submodule ℂ (PairM (Fin d) α) where
  carrier := {X | Descendant P k R hV a z X}
  zero_mem' := .zero
  add_mem' := fun hx hy => .add hx hy
  smul_mem' := fun c _ hx => .smul c hx

lemma supported (h : Descendant P k R hV a z X) : P.P k * X = X := by
  induction h with
  | start hh _ => exact hh.1
  | zero => rw [mul_zero]
  | add _ _ hi hj => rw [mul_add,hi,hj]
  | smul c _ hi => rw [mul_smul_comm,hi]
  | lower j _ hi => rw [← mul_assoc,(lift_inv hV P k (R.F_mem j)).eq,mul_assoc,hi]

lemma right (h : Descendant P k R hV a z X) (Y : PairM (Fin d) α) :
    Descendant P k R hV a z (X*Y) := by
  induction h with
  | start hh he =>
    obtain ⟨hp,hu⟩ := hh
    exact .start ⟨by rw [← mul_assoc,hp],fun j => by rw [← mul_assoc,hu,zero_mul]⟩
      (by rw [← mul_assoc,he,smul_mul_assoc])
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hi hj => rw [add_mul]; exact .add hi hj
  | smul c _ hi => rw [smul_mul_assoc]; exact .smul c hi
  | lower j _ hi => rw [mul_assoc]; exact .lower j hi

lemma cartan (h : Descendant P k R hV a z X) (b : I) :
    Descendant P k R hV a z (lift B hV (R.H b) * X) := by
  induction h with
  | start hh he =>
    exact .start (highest_H P k R hV b _ hh) (by
      rw [← mul_assoc,(lift_abelian B hV R a b).eq,mul_assoc,he,mul_smul_comm])
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hi hj => rw [mul_add]; exact .add hi hj
  | smul c _ hi => rw [mul_smul_comm]; exact .smul c hi
  | lower j h ih =>
    have he := lift_shift B hV R b j
    rw [ad_apply,sub_eq_iff_eq_add] at he
    rw [← mul_assoc,he,add_mul,smul_mul_assoc,mul_assoc (lift B hV (R.F j))]
    exact .add (.smul _ (.lower j h)) (.lower j ih)

lemma sum {L : Type} [Fintype L] (f : L → PairM (Fin d) α)
    (h : ∀ i, Descendant P k R hV a z (f i)) :
    Descendant P k R hV a z (∑ i, f i) :=
  (space P k R hV a z).sum_mem (fun i _ => h i)

lemma raise (h : Descendant P k R hV a z X) (i : J) :
    Descendant P k R hV a z (lift B hV (R.E i) * X) := by
  induction h generalizing i with
  | start hh _ => rw [hh.2 i]; exact .zero
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hi hj => rw [mul_add]; exact .add (hi i) (hj i)
  | smul c _ hi => rw [mul_smul_comm]; exact .smul c (hi i)
  | @lower j X h ih =>
    have he := lift_bracket B hV (R.root i) (R.F_mem j)
    rw [ad_apply,sub_eq_iff_eq_add] at he
    rw [← mul_assoc,he,add_mul,mul_assoc (lift B hV (R.F j))]
    refine .add ?_ (.lower j (ih i))
    by_cases hij : i = j
    · subst i
      obtain ⟨c,hc⟩ := R.coroot hV j
      rw [hc,map_sum,Finset.sum_mul]
      refine sum _ fun b => ?_
      rw [map_smul,smul_mul_assoc]
      exact .smul _ (h.cartan b)
    rw [ad_skew,RootBrackets.F,R.mixed j i (Ne.symm hij),map_neg,map_sum,neg_mul,
      Finset.sum_mul,← neg_one_smul ℂ]
    refine .smul _ (sum _ fun b => ?_)
    rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc]
    exact .add (.smul _ (ih b)) (.smul _ (.lower b h))

theorem all (hi : P.Irreducible) (h : Descendant P k R hV a z X) (hn : X ≠ 0) :
    Descendant P k R hV a z (P.P k) := by
  have hs : Stable (generators V B) (space P k R hV a z) :=
    lift_stable hV (R:=R) (fun b _ hx => cartan hx b) (fun i _ hx => raise hx i)
      (fun j _ hx => lower j hx) (fun Y _ hx => right hx Y)
  exact (block (j:=k) hi).range hs (generators_herm V B) (fun _ hy => supported hy) h hn

end Descendant
end Reduction
end Kpz.ThermalCurrent
