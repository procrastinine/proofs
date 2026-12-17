import Kpz.ThermalCurrent.VertexDifference

/-!
# Product rule for mixed differences

When some sites are omitted in both factors, the mixed difference
of their product picks out which of the marked sites must be used
by the first factor. A second expansion separates sites traced at
the output.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

section

variable {ι W Z : Type} [DecidableEq ι] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] {A B D : Finset ι} {p : ι}

theorem mixed_apply (B D : Finset ι) (L : Finset ι → W →ₗ[ℂ] Z) (X : W) :
    mixed B D L X = mixed B D (fun E => L E X) := by
  simp only [mixed,LinearMap.sum_apply,LinearMap.smul_apply]

theorem mixed_map (B D : Finset ι) (L : W →ₗ[ℂ] Z) (X : Finset ι → W) :
    L (mixed B D X) = mixed B D (fun E => L (X E)) := by
  simp only [mixed,map_sum,map_smul]

theorem mixed_leibniz (B D : Finset ι) (L : Finset ι → W →ₗ[ℂ] Z) (X : Finset ι → W) :
    mixed B D (fun E => L E (X E)) =
      ∑ A ∈ D.powerset, mixed (B ∪ (D \ A)) A L (mixed B (D \ A) X) := by
  induction D using Finset.induction_on generalizing B with
  | empty => simp [mixed_empty]
  | @insert p D hp ih =>
    rw [mixed_insert B hp,ih,ih,sum_powerset_insert hp,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hn := Finset.notMem_mono (Finset.mem_powerset.mp hA) hp
    have hs : p ∉ D \ A := fun h => hp (mem_sdiff.mp h).1
    have h₁ : insert p D \ A = insert p (D \ A) := by ext; simp; grind
    have h₂ : insert p D \ insert p A = D \ A := by ext; simp; grind
    rw [h₁,h₂,mixed_insert B hs,mixed_insert _ hn,Finset.union_insert,
      Finset.insert_union,map_sub,LinearMap.sub_apply,sub_add_sub_cancel]

theorem mixed_expand (B : Finset ι) (ha : Disjoint A D) (X : Finset ι → W) :
    mixed (B ∪ D) A X = ∑ L ∈ D.powerset, mixed B (A ∪ L) X := by
  induction D using Finset.induction_on generalizing A with
  | empty => simp
  | @insert p D hp ih =>
    have hn : p ∉ A := fun h => Finset.disjoint_left.mp ha h (mem_insert_self ..)
    have hd : Disjoint A D := ha.mono_right (subset_insert ..)
    have hd' : Disjoint (insert p A) D := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hp,hd⟩
    rw [sum_powerset_insert hp,← ih hd,Finset.union_insert]
    simp_rw [Finset.union_insert,← Finset.insert_union]
    rw [← ih hd',mixed_insert _ hn,add_sub_cancel,Finset.insert_union]

end

theorem mixed_power_next (R : Gate α d) (B S : Finset (Fin n)) (Q : Obs d n) (k : ℕ) :
    mixed B S (power R Q (k+1)) =
      ∑ A ∈ S.powerset, mixed (B ∪ (S \ A)) A (sweep R) (mixed B (S \ A) (power R Q k)) := by
  rw [show power R Q (k+1) = fun E => sweep R E (power R Q k E) from
    funext (power_next R Q k)]
  exact mixed_leibniz ..

end Sparse
end Kpz.ThermalCurrent
