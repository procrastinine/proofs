import Kpz.YangianBoundary.Ambient

/-!
# Only the multiset of rapidities matters

Yang--Baxter interchanges, changes of labels, and padding by idle
spins identify the normalized pressure of any two simple rows with
the same rapidities, even in different ambient volumes.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L M : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

lemma labels {α : Type} {l k : List α} (hl : l.Nodup) (hk : k.Nodup)
    (he : l.length = k.length) : ∃ σ : Equiv.Perm α, l.map σ = k := by
  let f := fun i : Fin l.length => k.get (Fin.cast he i)
  have hf : Function.Injective f :=
    (List.nodup_iff_injective_get.mp hk).comp (Fin.cast_injective he)
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair l.get f
    (List.nodup_iff_injective_get.mp hl) hf
  refine ⟨σ,List.ext_get (by simp [he]) ?_⟩
  intro i hi hj
  simpa [f] using hs ⟨i,by omega⟩

variable {p q : Fin L} {r : Fin M} {l : Word p} {k : Word q}

lemma probe_distinct (hl : (nodes l).Nodup) : (p :: nodes l).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,hl⟩
  intro e
  obtain ⟨a,_,ha⟩ := List.mem_map.mp e
  exact a.fresh ha.symm

lemma letters_equal {l k : Word p} (hn : nodes l = nodes k)
    (hs : l.map Letter.shift = k.map Letter.shift) : l = k := by
  induction l generalizing k with
  | nil => cases k <;> simp_all
  | cons a l ih =>
    cases k with
    | nil => simp at hs
    | cons b k =>
      rw [nodes,nodes,List.map_cons,List.map_cons,List.cons.injEq] at hn
      rw [List.map_cons,List.map_cons,List.cons.injEq] at hs
      have e : a = b := by
        cases a
        cases b
        simp only [Letter.mk.injEq]
        exact ⟨hn.1,hs.1⟩
      rw [e,ih hn.2 hs.2]

lemma aligned (hl : (nodes l).Nodup) (hk : (nodes k).Nodup)
    (he : l.map Letter.shift = k.map Letter.shift) (x : Flows) :
    (system Q v μ l).value x = (system Q v μ k).value x := by
  have hlen := congrArg List.length he
  simp only [List.length_map] at hlen
  obtain ⟨σ,hσ⟩ := labels (probe_distinct hl) (probe_distinct hk)
    (by simp [nodes,hlen])
  rw [List.map_cons,List.cons.injEq] at hσ
  obtain ⟨rfl,hn⟩ := hσ
  have e : l.map (rename σ.toEmbedding) = k :=
    letters_equal ((rename_nodes ..).trans hn) ((rename_shifts ..).trans he)
  exact (system_permute Q v μ σ l x).symm.trans (by rw [e])

lemma exchange_labels (hl : (nodes l).Nodup) (hk : (nodes k).Nodup)
    (he : (l.map Letter.shift).Perm (k.map Letter.shift)) (x : Flows) :
    (system Q v μ l).value x = (system Q v μ k).value x := by
  have ht : Relation.Comp (fun l k => l = List.map Letter.shift k) List.Perm
      (l.map Letter.shift) k := by
    rw [List.eq_map_comp_perm]
    exact he
  obtain ⟨k',he',hp⟩ := ht
  exact (aligned Q v μ hl ((hp.map Letter.site).nodup_iff.mpr hk) he' x).trans
    (reorder Q v μ hp ((hp.map Letter.site).nodup_iff.mpr hk) x)

theorem rapidities {w : Word r} (hl : (nodes l).Nodup) (hw : (nodes w).Nodup)
    (he : (l.map Letter.shift).Perm (w.map Letter.shift)) (x : Flows) :
    (system Q v μ l).value x = (system Q v μ w).value x := by
  have hL : L ≤ L+M := by omega
  have hM : M ≤ L+M := by omega
  rw [← system_pad Q v μ hL l,← system_pad Q v μ hM w]
  refine exchange_labels Q v μ ?_ ?_ ?_ x
  · rw [rename_nodes]
    exact hl.map (Fin.castLEEmb hL).injective
  · rw [rename_nodes]
    exact hw.map (Fin.castLEEmb hM).injective
  · rwa [rename_shifts,rename_shifts]

end Kpz.Yangian.BoundaryRow
