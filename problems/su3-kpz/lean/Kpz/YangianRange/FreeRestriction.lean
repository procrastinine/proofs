import Kpz.YangianRange.FieldRemoval
import Kpz.YangianRange.Top

/-!
# Free restrictions of interactions to finite intervals

An interaction is freely restricted when taking the normalized
partial trace onto any subinterval gives its Hamiltonian there.
We use the dual form against an arbitrary local observable.
A translation sum has this property if both endpoint traces of
each density vanish, even if some sites in its interior are idle.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def Free (F : ∀ L, Obs d L) : Prop :=
  ∀ ⦃o n L : ℕ⦄, o+n ≤ L → ∀ X : Obs d n,
    ntr (padL d 0 L o n X * F L) = ntr (X * F n)

variable {A : Obs d (m+1)} {F H : ∀ L, Obs d L} {k : ℕ}

lemma Full.outside (ha : Full A) (X : Obs d n) (h : k+m < L)
    (hout : k < o ∨ o+n ≤ k+m) :
    ntr (padL d 0 L o n X * padL d 0 L k (m+1) A) = 0 := by
  rw [ntr_mul_comm]
  rcases hout with hl | hr
  · exact Canonical.orthogonal ha.left h (pad_after X _ hl)
  let i : Fin L := ⟨k+m,h⟩
  rw [← ntr_ptr i,MU.ptr_mul_right _ (pad_before X i hr),ptr_pad (by omega) (Fin.last m) _ rfl,
    ha.right,map_zero,zero_mul,ntr_zero]

lemma Full.free (ha : Full A) : Free (interval A) := by
  intro o n L h X
  let I := (range (n-m)).image (o+·)
  have hi : I ⊆ range (L-m) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢
    omega
  rw [interval,interval,Finset.mul_sum,Finset.mul_sum,ntr_sum,ntr_sum,
    ← Finset.sum_subset hi (fun j hj hn => ha.outside X (by have := mem_range.mp hj; omega)
      (by
        by_contra! h'
        apply hn
        exact mem_image.mpr ⟨j-o,mem_range.mpr (by omega),by omega⟩))]
  rw [show I = _ from rfl,sum_image (fun i _ j _ => Nat.add_left_cancel)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [← pad_nested h (show j+(m+1) ≤ n by omega),← padL_mul h,ntr_pad h]

namespace Free

lemma sub (hf : Free F) (hg : Free H) : Free (fun L => F L - H L) := by
  intro o n L h X
  rw [Matrix.mul_sub,ntr_sub,hf h,hg h,Matrix.mul_sub,ntr_sub]

lemma sum {ι : Type*} (s : Finset ι) (Y : ι → ∀ L, Obs d L)
    (hy : ∀ i ∈ s, Free (Y i)) : Free (fun L => ∑ i ∈ s, Y i L) := by
  intro o n L h X
  rw [Finset.mul_sum,ntr_sum,Finset.mul_sum,ntr_sum]
  exact sum_congr rfl fun i hi => hy i hi h X

lemma field {Y : One d} (hy : ntr Y = 0) : Free (sumSpin Y) := by
  let A := loc (0:Fin 1) Y
  have ha : Full A := ⟨Canonical.loc_zero hy 0,Canonical.loc_zero hy 0⟩
  have e : interval A = sumSpin Y := by
    funext L
    rw [interval,Nat.sub_zero,← Fin.sum_univ_eq_sum_range,sumSpin]
    exact sum_congr rfl fun i _ => padL_loc (by omega) 0 _ i rfl Y
  rw [← e]
  exact ha.free

lemma variation (hf : Free F) (Y : One d) : Free (fun L => adM (F L) (sumSpin Y L)) := by
  intro o n L h X
  rw [← ntr_ad_swap,ntr_mul_comm,← ntr_ad_swap,sumSpin_ad h,hf h,
    ntr_ad_swap,ntr_mul_comm,ntr_ad_swap]

end Free

end Kpz.Yangian.Range
