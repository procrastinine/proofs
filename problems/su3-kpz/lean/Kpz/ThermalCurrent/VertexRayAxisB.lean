import Kpz.ThermalCurrent.VertexRayTypeB
import Kpz.ThermalCurrent.VertexRayHalf
import Kpz.ThermalCurrent.VertexRayEdge

/-!
# The positive roots and Weyl vector in type B

For two distinct short roots the difference operator is present by
the coordinate hypothesis. Its nonzero commutator with a short root
forces the sum operator by equality of the raising and lowering norms
in orthogonal directions. This recovers the full positive system.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace OddFrame

variable (D : OddFrame U) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fun _ => 1/2) x)

private lemma orthogonal_sum {a b k : J} (h : RootFrame U ρ)
    (hc : U.N a b k ≠ 0) (ho : U.values (U.rootWeight a) k = 0) :
    ∃ j, U.N a k j ≠ 0 := by
  have : Nonempty J := ⟨a⟩
  by_contra! hn
  have hz : adM (U.E a) (U.E k) = 0 := by simp [U.raise,hn]
  have ht := U.norm_identity a k
  rw [hz,ho,ms_zero,sub_zero,zero_mul,mul_zero] at ht
  have hm := ms_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left h.positive.ne')
  have hs : adM (U.E a) (U.F k) = 0 := by
    have he := congrArg Matrix.conjTranspose hm
    rw [RootBrackets.F,ad_apply,conjTranspose_sub,conjTranspose_mul,
      conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at he
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  have hh := ntr_ad (U.E a) (U.E b) (U.F k)
  rw [Reduction.root_commutator h hc,hs,mul_zero,ntr_zero,neg_zero,
    smul_mul_assoc,ntr_smul,ntr_mul_comm] at hh
  have he := (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hc)
  exact (ms_pos (h.faithful k)).ne' (by simpa [ms,RootBrackets.F] using congrArg Complex.re he)

include D H

lemma sums (a b : Fin n) (hab : a < b) :
    ∃ j, U.rootWeight j = Pi.single a 1 + Pi.single b 1 := by
  obtain ⟨i,hi⟩ := D.short b
  have : Nonempty J := ⟨i⟩
  obtain ⟨j,hj⟩ := D.differences _ _ hab
  obtain ⟨k,hk⟩ := D.short a
  have hp : U.values (U.rootWeight i) j < 0 := by
    change U.rootWeight i ⬝ᵥ U.rootWeight j < 0
    rw [hi,hj,single_dotProduct,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne hab.ne.symm]
    norm_num
  have he : U.rootWeight k = U.rootWeight i + U.rootWeight j := by rw [hi,hj,hk]; abel
  have hc := RootBasis.add_at H.positive H.distinct (H.faithful i) (H.faithful j) hp he
  have ho : U.values (U.rootWeight i) k = 0 := by
    change U.rootWeight i ⬝ᵥ U.rootWeight k = 0
    rw [hi,hk,single_dotProduct,Pi.single_eq_of_ne hab.ne.symm,mul_zero]
  obtain ⟨l,hl⟩ := orthogonal_sum H hc ho
  exact ⟨l,by rw [RootBasis.weight_add hl,hi,hk,add_comm]⟩

theorem half (i : Fin n) : ρ i = n - (i.val:ℝ) - 1/2 := by
  have he := SignedRoots.half H (δ:=1) (c:=1) zero_lt_one zero_lt_one
  suffices ρ i = 1/2 + 1*((n:ℝ)-1-i.val) by linarith
  refine he ?_ ?_ i
  · intro j
    rcases D.roots j with ⟨a,ha⟩ | ⟨a,b,h,ha|ha⟩
    · exact ⟨⟨a,none⟩,ha⟩
    · exact ⟨⟨a,some (⟨b,h⟩,true)⟩,by simpa [SignedRoots.weight] using ha⟩
    exact ⟨⟨a,some (⟨b,h⟩,false)⟩,by simpa [SignedRoots.weight,SignedRoots.single_neg,sub_eq_add_neg] using ha⟩
  rintro ⟨a,_|⟨b,_|_⟩⟩
  · exact D.short a
  · simpa [SignedRoots.weight,SignedRoots.single_neg,sub_eq_add_neg] using D.differences a b.val b.property
  simpa [SignedRoots.weight] using D.sums H a b.val b.property

end OddFrame
end Kpz.ThermalCurrent
