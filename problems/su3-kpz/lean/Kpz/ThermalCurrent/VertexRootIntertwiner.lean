import Kpz.ThermalCurrent.VertexRootWeight

/-!
# Distinct highest weights exclude intertwiners

An intertwiner carries a highest vector to a highest vector of the
same weight or to zero. In the latter case its kernel contains the
whole source summand, by irreducibility.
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

variable {wt : F → I → ℝ} {j k : F} {M : PairM (Fin d) α}

private lemma joint_comm (hc : ∀ b, Commute M (generators V B b))
    {X : One d} {Y : Mat α} (h : ∃ z, V.lc z = X ∧ B.lc z = Y) :
    Commute M (joint X Y) := by
  obtain ⟨z,rfl,rfl⟩ := h
  show _ * _ = _ * _
  rw [joint,V.lc_apply,B.lc_apply,sum_kron,kron_sum,← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_kronecker,kronecker_smul,← smul_add,mul_smul_comm,smul_mul_assoc]
  exact congrArg (fun X => z b • X) (hc b).eq

theorem no_map (D : P.HighestSectors R H E wt) (hne : wt j ≠ wt k)
    (hl : P.P j * M = M) (hr : M * P.P k = M)
    (hc : ∀ b, Commute M (generators V B b)) : M = 0 := by
  obtain ⟨X,hx,hk,he⟩ := D.source k
  have hv : M * X = 0 := by
    by_contra hn
    have hh : P.P j * (M * X) = M * X := by rw [← mul_assoc,hl]
    have hp (i : J) : joint (R.E i) (E i) * (M * X) = 0 := by
      rw [← mul_assoc,← (joint_comm hc (D.positive i)).eq,mul_assoc,he,mul_zero]
    apply hne
    ext a
    have hd := D.weight j _ hh hp a
    rw [← mul_assoc,← (joint_comm hc (D.cartan a)).eq,mul_assoc,D.weight k X hk he,
      mul_smul_comm] at hd
    exact Complex.ofReal_injective (smul_left_injective ℂ hn hd.symm)
  let S := support P k ⊓ LinearMap.ker (LinearMap.mulLeft ℂ M)
  have hs (Y : PairM (Fin d) α) : Y ∈ S ↔ P.P k * Y = Y ∧ M * Y = 0 := Iff.rfl
  have hi : Stable (generators V B) S := by
    constructor
    · intro b Y hY
      obtain ⟨ha,hb⟩ := (hs Y).mp hY
      have h : Commute (P.P k) (generators V B b) := P.inv k b
      exact (hs _).mpr ⟨by rw [← mul_assoc,h.eq,mul_assoc,ha],
        by rw [← mul_assoc,(hc b).eq,mul_assoc,hb,mul_zero]⟩
    intro Z Y hY
    obtain ⟨ha,hb⟩ := (hs Y).mp hY
    exact (hs _).mpr ⟨by rw [← mul_assoc,ha],by rw [← mul_assoc,hb,zero_mul]⟩
  have ht : P.P k ∈ S := (block D.irreducible).range hi (generators_herm V B)
    (fun Y hY => ((hs Y).mp hY).1) ((hs _).mpr ⟨hk,hv⟩) hx
  exact hr.symm.trans ((hs _).mp ht).2

end Reduction
end Kpz.ThermalCurrent
