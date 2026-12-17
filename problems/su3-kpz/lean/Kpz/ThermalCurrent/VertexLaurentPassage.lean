import Kpz.ThermalCurrent.VertexLaurentData

/-!
# The interchange estimate on a word of earlier coefficients

The braid determines a leading action on each matrix entry. Total
spin conservation identifies its derivatives with the commutators
on the earlier register. A product then costs one extra relative
width beyond its own degree, uniformly in the number of earlier rows.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {U W H : Table (Pair α β) ι}

variable {c : I → ℂ}

def coefficient (B : ∀ i, Series (α i) d) (k : ℕ) : Table α (Fin d) :=
  Matrix.of fun i j => letter B ⟨k,i,j,false⟩

lemma earlier_eq (k : ℕ) : earlier B β k = earlierTable β (coefficient B k) := rfl

lemma fine_coefficient (hk : 0 < k) :
    Fine B τ k 0 (earlier B β k) := by
  intro i j
  let a : Index d := ⟨k,i,j,false⟩
  have ha : a.degree = k := rfl
  have hu : Homogeneous B τ k 0 (left β (tokens B [a])) :=
    .raw (by simp [Valid,ha,hk]) (by simp [ha])
  rw [tokens_cons,tokens_nil,mul_one] at hu
  exact hu

variable {T : Fin N → Family α} {D : Fin N → Mat (Fin d)} {R : Table β (Fin d)}

structure Passage (B : ∀ i, Series (α i) d) (M : Exchange α β) (J : Noise τ β N)
    (T : Fin N → Family α) (D : Fin N → Mat (Fin d)) (R : Table β (Fin d))
    (c : I → ℂ) : Prop where
  lead : Leading B J (-D) R c
  herm : ∀ a, dagger (T a) = T a
  invariant : ∀ k, 0 < k → ∀ a, Commute
    (Matrix.scalar (Fin d) (T a) + fixed α (D a)) (coefficient B k)
  braid : ∃ Z H A : Blocks α β d, Braid B M Z H A ∧
    ∀ k, 0 < k → Z * earlier B β k * A =
      freshTable α R * earlier B β k * star (freshTable α R)

namespace Passage

variable (p : Passage B M J T D R c)
include p

lemma resolves : Resolves B M := by
  obtain ⟨_,_,_,h,_⟩ := p.braid
  exact h.resolves

lemma single (hk : 0 < k) (i j : Fin d) :
    Approx B M J k (differentiate T (coefficient B k i j))
      (M.act (left β (coefficient B k i j))) := by
  have he : ∀ a, Matrix.scalar (Fin d) (T a)*coefficient B k -
      coefficient B k*Matrix.scalar (Fin d) (T a) =
      fixed α ((-D) a)*coefficient B k - coefficient B k*fixed α ((-D) a) := by
    intro a
    have ht := (p.invariant k hk a).eq
    rw [add_mul,mul_add] at ht
    rw [Pi.neg_apply,map_neg,neg_mul,mul_neg]
    rw [eq_sub_of_add_eq ht]
    abel
  rw [differentiate.entry he]
  refine ⟨_,p.lead.jet (fine_coefficient hk) i j,?_⟩
  obtain ⟨_,_,_,h,hc⟩ := p.braid
  have hr := h.replace_coeff hk
  rw [hc _ hk] at hr
  exact hr i j

lemma moved (a : Index d) (ha : 0 < a.degree) :
    Approx B M J a.degree (differentiate T (letter B a)) (M.act (left β (letter B a))) := by
  rcases a with ⟨k,i,j,b⟩
  cases b
  · exact p.single ha i j
  have hx := (p.single ha i j).adj
  rw [← differentiate.adj p.herm,Exchange.act_star,left_star] at hx
  exact hx

lemma moved_word {w : List (Index d)} (hw : Valid w) :
    Approx B M J (weight Index.degree w) (differentiate T (tokens B w))
      (M.act (left β (tokens B w))) := by
  induction w with
  | nil =>
    rw [weight_nil,tokens_nil,map_one,map_one]
    exact .one
  | cons a w ih =>
    rw [weight_cons,tokens_cons,differentiate.prod,map_mul,map_mul]
    exact (p.moved a (hw a List.mem_cons_self)).prod
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

end Passage
end Kpz.ThermalCurrent.Laurent
