import Kpz.ThermalCurrent.VertexLaurentSymbol

/-!
# Linear and quadratic parts of the action on a matrix entry

The quadratic term of a conjugation is computed from the double
commutator with its linear part. Terms which are scalar on the physical
interval therefore cancel before the trace is estimated.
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

def entryData (D : Fin N → Mat ι) (A : Table α ι) (i j : ι) : Data α N where
  val := A i j
  grad a := (fixed α (D a)*A - A*fixed α (D a)) i j
  lap := (∑ a, (fixed α (D a) * (fixed α (D a)*A - A*fixed α (D a)) -
     (fixed α (D a)*A - A*fixed α (D a)) * fixed α (D a))) i j

lemma table_star_scale (R : Table β ι) (c : I → ℂ) : star (c • R) = star c • star R := by
  ext i j : 1
  ext1 t
  change (c t • R j i t)ᴴ = star (c t) • (R j i t)ᴴ
  rw [conjTranspose_smul]

namespace Noise

variable (J : Noise τ β N)

def lead (D : Fin N → Mat ι) (c : I → ℂ) : Table β ι := J.symbol D + c • 1

lemma lead_bound (hc : Bound τ 1 c) (D : Fin N → Mat ι) :
    TableBound τ 1 (J.lead D c) :=
  (J.symbol_bound D).add (TableBound.one.scale hc)

lemma lead_skew (hd : ∀ a, (D a)ᴴ = D a) (hc : star c = -c) :
    star (J.lead D c) = -J.lead D c := by
  rw [lead,star_add,table_star_scale,star_one,J.symbol_skew hd,hc,neg_smul,neg_add]

lemma lead_shift (D : Fin N → Mat ι) (c : I → ℂ)
    (U : Table (Pair α β) ι) :
    freshTable α (J.lead D c) * U - U * freshTable α (J.lead D c) =
      freshTable α (J.symbol D) * U - U * freshTable α (J.symbol D) := by
  rw [lead,map_add,fresh_scale,map_one,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,add_sub_add_right_eq_sub]

lemma linear_action (D : Fin N → Mat ι) (c : I → ℂ) (A : Table α ι) (i j : ι) :
    (freshTable α (J.lead D c)*earlierTable β A -
      earlierTable β A*freshTable α (J.lead D c)) i j = J.first (entryData D A i j) := by
  rw [J.lead_shift,J.mix,J.mix_right,← sum_sub_distrib,Matrix.sum_apply,first]
  apply Finset.sum_congr rfl
  intro a _
  simp only [entryData,Matrix.sub_apply,Matrix.scalar_apply,Matrix.mul_diagonal,
    earlier_apply,map_sub,sub_mul]

private lemma laplace_split (A : Table α ι) (D : Fin N → Mat ι) :
    (∑ a, (fixed α (D a) * (fixed α (D a)*A - A*fixed α (D a)) -
      (fixed α (D a)*A - A*fixed α (D a)) * fixed α (D a))) =
    (∑ a, fixed α (D a) * 1 * fixed α (D a)) * A -
      (∑ a, fixed α (D a) * A * fixed α (D a)) -
      ((∑ a, fixed α (D a) * A * fixed α (D a)) -
        A * (∑ a, fixed α (D a) * 1 * fixed α (D a))) := by
  simp only [Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  noncomm_ring

lemma double_action (D : Fin N → Mat ι) (c : I → ℂ) (A : Table α ι) (i j : ι) :
    let K := freshTable α (J.lead D c)
    let X := earlierTable β A
    average (K*(K*X-X*K)-(K*X-X*K)*K) i j =
      J.second (entryData D A i j) + J.second (entryData D A i j) := by
  dsimp only
  rw [J.lead_shift,J.lead_shift]
  let Y := freshTable α (J.symbol D)
  have hy : average (Y*Y) = (J.μ+J.μ) •
      earlierTable β (∑ a, fixed α (D a) * 1 * fixed α (D a)) := by
    simpa only [map_one,mul_one] using J.pair (1:Table α ι) D D
  have hz : average (Y * (Y*earlierTable β A-earlierTable β A*Y) -
      (Y*earlierTable β A-earlierTable β A*Y)*Y) =
      (J.μ+J.μ) • earlierTable β (∑ a, (fixed α (D a) * (fixed α (D a)*A - A*fixed α (D a)) -
      (fixed α (D a)*A - A*fixed α (D a)) * fixed α (D a))) := by
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc Y (earlierTable β A),mul_assoc (earlierTable β A),
      map_sub,map_sub,map_sub,average_right,average_left,hy,J.pair A D D,laplace_split]
    simp only [map_mul,map_sub,smul_mul_assoc,mul_smul_comm,smul_sub]
  rw [hz,Matrix.smul_apply,earlier_apply,add_smul]
  rfl

end Noise

end Kpz.ThermalCurrent.Laurent
