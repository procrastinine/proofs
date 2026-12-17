import Kpz.ThermalCurrent.VertexLaurentPassage

/-!
# The physical sweep and the effect of crossing earlier rows

The change made to a fresh gate by the interchange costs at least
one power of the relative width. We extend this observation to
products of the fresh gates on a physical interval.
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
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D L : Table α ι} {R S T : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

abbrev crossed (M : Exchange α β) :
    Table (Pair α β) ι →ₐ[ℂ] Table (Pair α β) ι := M.act.mapMatrix

lemma crossed_star (U : Table (Pair α β) ι) :
    crossed M (star U) = star (crossed M U) := by
  ext i j : 1
  exact (M.act_star (U j i)).symm

lemma crossed_fixed (X : Mat ι) : crossed M (fixed (Pair α β) X) = fixed (Pair α β) X := by
  ext i j : 1
  change M.act (fixed (Pair α β) X i j) = _
  rw [fixed_apply,map_smul,map_one]

def Blended (B : ∀ i, Series (α i) d) (M : Exchange α β) (k : ℕ)
    (U : Table (Pair α β) ι) := ∀ i j, Dirty B M k (U i j)

lemma Fine.blended (hu : Fine B τ k n U) (M : Exchange α β) : Blended B M k U :=
  fun i j => ((hu i j).clean M).dirty

lemma TableBound.blended (hr : TableBound τ n R) (B : ∀ i, Series (α i) d)
    (M : Exchange α β) : Blended B M 0 (freshTable α R) :=
  hr.fresh.blended M

namespace Blended

lemma zero : Blended B M k (0:Table (Pair α β) ι) := fun _ _ => .zero

lemma add (hu : Blended B M k U) (hw : Blended B M k W) : Blended B M k (U+W) :=
  fun i j => (hu i j).add (hw i j)

lemma adj (hu : Blended B M k U) : Blended B M k (star U) :=
  fun i j => (hu j i).star

lemma mul (hu : Blended B M k U) (hw : Blended B M l W) : Blended B M (k+l) (U*W) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Span.sum fun a _ => (hu i a).mul (hw a j)

lemma mono (hu : Blended B M k U) (hl : l ≤ k) : Blended B M l U :=
  fun i j => (hu i j).mono hl

end Blended

structure Stable (B : ∀ i, Series (α i) d) (M : Exchange α β)
    (U : Table (Pair α β) ι) : Prop where
  base : Blended B M 0 U
  shift : Blended B M 1 (crossed M U - U)

namespace Stable

lemma one : Stable B M (1:Table (Pair α β) ι) := by
  refine ⟨?_,by rw [map_one,sub_self]; exact .zero⟩
  intro i j
  rw [Matrix.one_apply]
  split
  · exact .one
  exact .zero

lemma constant (X : Mat ι) : Stable B M (fixed (Pair α β) X) := by
  refine ⟨?_,by rw [crossed_fixed,sub_self]; exact .zero⟩
  rw [← fresh_fixed (α := α) (β := β)]
  exact (fixed_bound (τ := ⟨fun _ => 1,fun _ => one_pos,fun _ => le_rfl⟩) _).blended _ _

lemma adj (hu : Stable B M U) : Stable B M (star U) := by
  refine ⟨hu.base.adj,?_⟩
  rw [crossed_star,← star_sub]
  exact hu.shift.adj

lemma prod (hu : Stable B M U) (hw : Stable B M W) : Stable B M (U*W) := by
  have ht := (hw.shift.mono (by decide : 0 ≤ 1)).add hw.base
  rw [sub_add_cancel] at ht
  refine ⟨hu.base.mul hw.base,?_⟩
  rw [map_mul,show crossed M U * crossed M W - U*W =
    (crossed M U-U)*crossed M W+U*(crossed M W-W) by noncomm_ring]
  exact (hu.shift.mul ht).add (hu.base.mul hw.shift)

end Stable

structure Sweep (B : ∀ i, Series (α i) d) (M : Exchange α β) (J : Noise τ β N)
    (D : Fin N → Mat ι) (R : Table β ι) (c : I → ℂ) : Prop where
  lead : Leading B J D R c
  stable : Stable B M (freshTable α R)

namespace Sweep

lemma one : Sweep B M J (0 : Fin N → Mat ι) 1 0 :=
  ⟨.one,by rw [map_one]; exact .one⟩

lemma adj (hr : Sweep B M J D R c) (hu : star R * R = 1) :
    Sweep B M J (-D) (star R) (-c) :=
  ⟨hr.lead.adj hu,by rw [fresh_star]; exact hr.stable.adj⟩

lemma prod {e : I → ℂ} (hr : Sweep B M J D R c) (hs : Sweep B M J E S e)
    (he : ∀ a, Commute (D a) (E a)) : Sweep B M J (D+E) (R*S) (c+e) :=
  ⟨hr.lead.prod hs.lead he,by rw [map_mul]; exact hr.stable.prod hs.stable⟩

lemma approx (hr : Sweep B M J D R c) (X : Mat ι) (i j : ι) :
    Approx B M J 0 (entryData D (fixed α X) i j)
      (crossed M (freshTable α R * fixed (Pair α β) X * star (freshTable α R)) i j) := by
  have ha : Fine B τ 0 0 (earlierTable β (fixed α X)) := by
    rw [earlier_fixed,← fresh_fixed (α := α) (β := β)]
    exact (fixed_bound _).fresh
  have hx := ((hr.stable.prod (.constant X)).prod hr.stable.adj).shift
  rw [← earlier_fixed (α := α) (β := β)] at hx ⊢
  exact ⟨_,hr.lead.jet ha i j,hx i j⟩

end Sweep
end Kpz.ThermalCurrent.Laurent
