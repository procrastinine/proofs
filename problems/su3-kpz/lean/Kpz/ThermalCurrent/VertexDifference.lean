import Kpz.ThermalCurrent.VertexSparse

/-!
# Differences of transfer channels in selected sites

Each index marks whether the scattering gate at a given site is
present in every sweep. The mixed difference isolates terms which
require all marked sites.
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

section Difference

variable {ι W : Type} [DecidableEq ι] [AddCommGroup W] [Module ℂ W]
    {A B D : Finset ι} {p : ι}

def mixed (B S : Finset ι) (X : Finset ι → W) :=
  ∑ A ∈ S.powerset, (-1:ℂ)^(S.card-A.card) • X (B ∪ A)

theorem mixed_empty (B : Finset ι) (X : Finset ι → W) : mixed B ∅ X = X B := by
  simp [mixed]

theorem mixed_insert (B : Finset ι) (hp : p ∉ D) (X : Finset ι → W) :
    mixed B (insert p D) X = mixed (insert p B) D X - mixed B D X := by
  unfold mixed
  rw [sum_powerset_insert hp,card_insert_of_notMem hp,sub_eq_neg_add,← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hc := Finset.card_le_card (Finset.mem_powerset.mp ht)
    rw [show D.card+1-t.card=D.card-t.card+1 by omega,pow_succ,mul_neg_one,neg_smul]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hn := Finset.notMem_mono (Finset.mem_powerset.mp ht) hp
    rw [card_insert_of_notMem hn,Nat.add_sub_add_right,
      show B ∪ insert p t = insert p B ∪ t by ext; simp]

theorem mixed_sub (B D : Finset ι) (X Y : Finset ι → W) :
    mixed B D (fun E => X E - Y E) = mixed B D X - mixed B D Y := by
  simp only [mixed,smul_sub,Finset.sum_sub_distrib]

theorem mixed_shift (B D : Finset ι) (p : ι) (X : Finset ι → W) :
    mixed B D (fun E => X (insert p E)) = mixed (insert p B) D X := by
  simp only [mixed,Finset.insert_union]

theorem mixed_const (B : Finset ι) (D : Finset ι) (hd : D.Nonempty) (X : W) :
    mixed B D (fun _ => X) = 0 := by
  obtain ⟨p,hp⟩ := hd
  conv_lhs => rw [← Finset.insert_erase hp,mixed_insert _ (Finset.notMem_erase p D)]
  rw [← mixed_shift,sub_self]

end Difference

def power (R : Gate α d) (Q : Obs d n) (k : ℕ) (E : Finset (Fin n)) :=
  (sweep R E)^[k] Q

theorem power_next (R : Gate α d) (Q : Obs d n) (k : ℕ) (E : Finset (Fin n)) :
    power R Q (k+1) E = sweep R E (power R Q k E) :=
  Function.iterate_succ_apply' _ _ _

theorem power_full (R : Gate α d) (Q : Obs d n) (k : ℕ) :
    power R Q k univ = (R.TcU^[k]) Q := by
  unfold power
  rw [show ⇑(sweep R (univ : Finset (Fin n))) = R.TcU by funext X; exact sweep_full _ _]

def envelope (R : Gate α d) (Q : Fin N → Obs d n) (B S U : Finset (Fin n)) (k : ℕ) :=
  ‖fun a => traceSites U (mixed B S (power R (Q a) k))‖

end Sparse
end Kpz.ThermalCurrent
