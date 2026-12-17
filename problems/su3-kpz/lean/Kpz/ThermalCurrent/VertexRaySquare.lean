import Kpz.ThermalCurrent.VertexRootIntertwiner
import Kpz.Yangian.RationalSquare

/-!
# A rational interaction from a multiplicity-free square

Swapping the two factors intertwines the joint action. Distinct highest
weights force it to preserve each summand, where Schur's lemma makes it
scalar. This produces the swap resolution required for regularity at
zero rapidity.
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

variable {Q : PairSpectrum V V F} {wt : F → I → ℝ}

theorem Matching.self (R : RootBasis V I J) : Matching R V R.H R.E where
  cartan a := by obtain ⟨z,hz⟩ := R.cartan a; exact ⟨z,hz,hz⟩
  positive i := by obtain ⟨z,hz⟩ := R.root i; exact ⟨z,hz,hz⟩

lemma swap_scalar (D : Q.HighestSectors R R.H R.E wt)
    (h : Function.Injective wt) (j : F) :
    ∃ r : ℝ, swapM * Q.P j = (r:ℂ) • Q.P j := by
  classical
  have hs : ∀ b, Commute swapM (generators V V b) := fun b => swapM_inv _
  have hc (b : Fin N) : Commute (swapM * Q.P j) (generators V V b) :=
    (hs b).mul_left (Q.inv j b)
  have hr : swapM * Q.P j * Q.P j = swapM * Q.P j := by rw [mul_assoc,Q.idem]
  have hl : Q.P j * (swapM * Q.P j) = swapM * Q.P j := by
    calc
      _ = ∑ k, Q.P k * (swapM * Q.P j) := by
        symm
        refine Finset.sum_eq_single j ?_ (fun hn => (hn (mem_univ _)).elim)
        intro k _ hkj
        exact no_map D (h.ne hkj) (by rw [← mul_assoc,Q.idem])
          (by rw [mul_assoc,hr]) (fun b => (Q.inv k b).mul_left (hc b))
      _ = _ := by rw [← Finset.sum_mul,Q.complete,one_mul]
  obtain ⟨z,hz⟩ := D.irreducible j _ hl hr hc
  have hz₂ := congrArg ((swapM : Two d) * ·) hz
  rw [← mul_assoc,swapM_mul_swapM,one_mul,mul_smul_comm,hz,smul_smul] at hz₂
  have hsq : z ^ 2 = 1 := smul_left_injective ℂ (Q.nonzero j)
    (by dsimp; rw [pow_two,← hz₂,one_smul])
  rcases sq_eq_one_iff.mp hsq with he | he
  · exact ⟨1,by rw [Complex.ofReal_one,hz,he]⟩
  exact ⟨-1,by rw [Complex.ofReal_neg,Complex.ofReal_one,hz,he]⟩

theorem square_normalized (D : Q.HighestSectors R R.H R.E wt)
    (h : Function.Injective wt) :
    ∃ (n : ℕ) (T : TensorSquare V (Fin n)) (ν : Fin n → I → ℝ),
      T.pair.HighestSectors R R.H R.E ν ∧ T.shift = 2 * (N:ℝ) * V.cT := by
  choose ε hε using swap_scalar D h
  let e := (Fintype.equivFin F).symm
  let C := 2 * (N:ℝ) * V.cT
  let T : TensorSquare V (Fin (Fintype.card F)) :=
    { P := fun i => Q.P (e i)
      C := fun i => C + 2 * Q.x (e i)
      shift := C
      ε := fun i => ε (e i)
      complete := (Equiv.sum_comp e Q.P).trans Q.complete
      nonzero := fun i => Q.nonzero (e i)
      herm := fun i => Q.herm (e i)
      idem := fun i => Q.idem (e i)
      orth := fun i j hij => Q.orth _ _ (e.injective.ne hij)
      inv := fun i => Q.inv (e i)
      swap := fun i => hε (e i)
      casimir := fun i => by
        rw [show (C + 2 * Q.x (e i) - C)/2 = Q.x (e i) by ring]
        exact Q.eig (e i) }
  exact ⟨_,T,fun i => wt (e i),⟨fun i => D.irreducible (e i),D.cartan,
    D.positive,fun i => D.source (e i),fun i => D.weight (e i)⟩,rfl⟩

theorem square (D : Q.HighestSectors R R.H R.E wt)
    (h : Function.Injective wt) :
    ∃ (n : ℕ) (T : TensorSquare V (Fin n)) (ν : Fin n → I → ℝ),
      T.pair.HighestSectors R R.H R.E ν := by
  obtain ⟨n,T,ν,P,_⟩ := square_normalized D h
  exact ⟨n,T,ν,P⟩

end Reduction
end Kpz.ThermalCurrent
