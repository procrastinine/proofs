import Kpz.Profile.ScatterSuffix
import Kpz.Profile.WaveUniformCorners

/-!
# Products at a vertex of a finite family of lines

A product read from the right depends only on the labels already
traversed. The polynomial characterization of a suffix proves this
for any two complete paths, including paths that read the remaining
labels in different orders.
-/

noncomputable section

open Matrix Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {ι : Type} {n : ℕ} {s : ι → RowLabel} {A B L M I : List ι}
  {p q : ι → Plane (Fin n)} {R : ℝ}

theorem product_suffix_eq (hs : Separated s (A ++ L)) (hp : L.Perm M)
    (he : ∀ z, product s (A ++ L) p z = product s (B ++ M) q z) (z : ℂ) :
    product s L p z = product s M q z := by
  have hid : ∀ z, product s (A ++ L) p z = product s (A ++ L) p z := fun _ => rfl
  have hh : polyProduct s q M = polyProduct s p L := by
    refine suffix_unique s hs hid _ ?_ ?_ ?_
    · rw [hp.length_eq]
      exact degree_product s q M
    · rw [hp.length_eq]
      exact monic_product s q M
    intro w hw
    obtain ⟨i,hi,hi'⟩ := (mem_nodes s).mp hw
    exact suffix_equations s he w ((mem_nodes s).mpr ⟨i,hp.mem_iff.mp hi,hi'⟩)
  rw [← atZ_product,← atZ_product,hh]

theorem rail_suffix (ha : ∀ i, Small R (s i)) (hs : Separated s (A ++ L))
    (hp : L.Perm M) (he : ∀ z, product s (A ++ L) p z = product s (B ++ M) q z)
    (hr : 0 < R) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    rail ha L p w = rail ha M q w := by
  by_cases hz : w = 0
  · rw [hz,rail_origin,rail_origin]
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
  rw [rail_scalar _ _ _ w hw hn,rail_scalar _ _ _ w hw hn,product_suffix_eq hs hp he,
    (hp.map (fun i => prefactor n (ha i) w)).prod_eq]

theorem rail_vertex [NeZero n] (ha : ∀ i, Small R (s i)) (hs : Separated s I)
    {T V : (ι → Plane (Fin n)) → ι → Plane (Fin n)}
    (ht : Reorders s I (A ++ L) T) (hv : Reorders s I (B ++ M) V)
    (hp : L.Perm M) (hr : 0 < R) (p : ι → Plane (Fin n)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    rail ha L (T p) w = rail ha M (V p) w :=
  rail_suffix ha (hs.perm ht.perm) hp
    (fun z => (ht.factors p z).trans (hv.factors p z).symm) hr w hw

theorem suffix_labels [NeZero n] (hs : Separated s (A ++ L))
    (he : ∀ z, product s (A ++ L) p z = product s (B ++ L) q z)
    (i : ι) (hi : i ∈ L) : p i = q i := by
  have ht : Separated s L := (List.pairwise_append.mp hs).2.1
  exact product_unique s ht (fun _ _ => product_suffix_eq hs (List.Perm.refl _) he _) i hi

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
