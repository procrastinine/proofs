module

public import Quench.Waves.Sites

/-!
# Reading a half-filled arrow matrix one bond at a time
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}

variable [NeZero n] {K : Type*} [CommRing K] {d : K} {r : Bit → K}
  {f : Half n → K} {y : Half n} {g : Fin (2*n) → K}

/-- A bond is named by its right endpoint. The cut is the bond ending at zero. -/
theorem arrowMatrix_action
    (same : ∀ i, bits y.val (prev i) = bits y.val i → g i = 0)
    (swap : ∀ i, bits y.val (prev i) ≠ bits y.val i → ∀ z : Half n,
      (∀ p, bits z.val p = bits y.val (Equiv.swap (prev i) i p)) →
      g i = d * f y + (if i.val=0 then r (bits y.val i) else 1) * f z) :
    (arrowMatrix n d r *ᵥ f) y = ∑ i, g i := by
  rw [mulVec,dotProduct,site_sum]
  simp only [arrowMatrix,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [add_mul,sum_add_distrib]
  rw [add_comm (g _)]
  congr 1
  · have hp : prev (site j true) = site j false :=
      (finRotate _).symm_apply_eq.mpr (next_first j).symm
    by_cases hv : vertical y.val j = 0
    · have he : bits y.val (prev (site j true)) ≠ bits y.val (site j true) := by
        simpa [hp] using (vertical_zero _ _).mp hv
      let z : Half n := ⟨odd y.val j,odd_balanced hv y.2⟩
      have hz (w : Half n) : odd y.val j = w.val ↔ z=w :=
        ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      have hn : (site j true).val ≠ 0 := by simp [site]
      rw [swap _ he z (by rw [hp]; exact bits_odd hv)]
      simp [hn,hv,hz,ite_mul,add_mul,sum_add_distrib]
    have he : bits y.val (prev (site j true)) = bits y.val (site j true) := by
      simpa [hp] using not_ne_iff.mp (mt (vertical_zero _ _).mpr hv)
    simp [hv,same _ he]
  have hp : prev (site j false) = site (prev j) true := by
    apply (finRotate (2*n)).injective
    simp only [prev,next_second,Equiv.apply_symm_apply]
  by_cases hv : horizontal y.val j = 0
  · have he : bits y.val (prev (site j false)) ≠ bits y.val (site j false) := by
      simpa [hp] using ((horizontal_zero _ _).mp hv).symm
    let z : Half n := ⟨even y.val j,even_balanced hv y.2⟩
    have hz (w : Half n) : even y.val j = w.val ↔ z=w :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    have hn : (site j false).val = 0 ↔ j=0 := by rw [Fin.ext_iff]; simp [site]
    rw [swap _ he z (by rw [hp]; exact bits_even hv)]
    simp [hn,hv,hz,ite_mul,add_mul,sum_add_distrib]
  have he : bits y.val (prev (site j false)) = bits y.val (site j false) := by
    simpa [hp] using (not_ne_iff.mp (mt (horizontal_zero _ _).mpr hv)).symm
  simp [hv,same _ he]

end Quench.Bethe
end
