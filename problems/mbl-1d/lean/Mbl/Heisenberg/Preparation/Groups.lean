module

public import Mbl.Heisenberg.Preparation.Anchor
public import Mbl.Heisenberg.Preparation.Crowding

/-!
# Testing small groups of levels in pairs

When the unperturbed sample is outside the crowding event, each
isolated group has at most 2^r elements. Any pair of eigenvalues of
a nearby matrix is covered by the union of two groups.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x v : Sample}
    (P : CoreProblem u I M J) (h : Size u r J)

structure Groups (u : ℝ) (r : ℕ) (I : Finset ℤ) (x : Sample) where
  set : Config I → Finset (Config I)
  mem : ∀ i, i ∈ set i
  sep : ∀ i, Separated (classicalLevels u I x) (set i) (u^(-400:ℤ))
  size : ∀ i, (set i).card ≤ 2^r

namespace Groups

variable (g : Groups u r I x)

def pair (p : Cluster.Row I) := g.set p.1 ∪ g.set p.2

lemma gap (p : Cluster.Row I) :
    Separated (classicalLevels u I x) (g.pair p) (u^(-400:ℤ)) :=
  (g.sep _).union (g.sep _)

lemma pair_size (p : Cluster.Row I) : (g.pair p).card ≤ 2^(r+1) := by
  rw [pow_succ,mul_two]
  exact (card_union_le _ _).trans (Nat.add_le_add (g.size _) (g.size _))

include g in
lemma covers {A : Op I} (f : Frame A)
    (hs : Small (A - realDiag (classicalLevels u I x)) (u^(-400:ℤ)) (u^(-30:ℤ)))
    (i j : Config I) :
    ∃ p, i ∈ near (classicalLevels u I x) (g.pair p) (u^(-400:ℤ)) f.E ∧
      j ∈ near (classicalLevels u I x) (g.pair p) (u^(-400:ℤ)) f.E := by
  obtain ⟨a,ha⟩ := hs.covers f i
  obtain ⟨b,hb⟩ := hs.covers f j
  exact ⟨(a,b),mem_near.mpr ⟨a,mem_union_left _ (g.mem _),ha⟩,
    mem_near.mpr ⟨b,mem_union_right _ (g.mem _),hb⟩⟩

end Groups

include h P

lemma close_pair {i j k : Config I} (x : Sample)
    (hi : |classicalLevels u I x i-classicalLevels u I x k| ≤ dim (Config I) * u^(-400:ℤ))
    (hj : |classicalLevels u I x j-classicalLevels u I x k| ≤ dim (Config I) * u^(-400:ℤ)) :
    Cluster.close (i,j) (u^(-300:ℤ)) x := by
  have hh := abs_sub_le (classicalLevels u I x i) (classicalLevels u I x k)
    (classicalLevels u I x j)
  rw [abs_sub_comm (classicalLevels u I x k) (classicalLevels u I x j)] at hh
  have hb := h.raise (h.dim_le P.left_subset) (by decide : (-400:ℤ)< -399)
  have ht' : |classicalLevels u I x i-classicalLevels u I x j| < u^((-4:ℤ)+ -300) :=
    hh.trans_lt ((h.add (hi.trans hb) (hj.trans hb)).trans_lt (h.zlt (by decide)))
  unfold classicalLevels at ht'
  rw [← mul_sub,abs_mul,abs_of_pos (scale_pos h),zpow_add₀ h.pos.ne'] at ht'
  exact (mul_lt_mul_iff_right₀ (scale_pos h)).mp ht'

lemma groups (hn : x ∉ Cluster.crowded I r (u^(-300:ℤ))) : Nonempty (Groups u r I x) := by
  choose S hm hs hd using exists_separated (classicalLevels u I x) (h.zpos (-400))
  refine ⟨⟨S,hm,hs,fun i => le_of_not_gt fun hi => hn ⟨S i,hi,fun a ha b hb =>
    P.close_pair h _ (hd i a ha) (hd i b hb)⟩⟩⟩

end CoreProblem

end Rotation

end Mbl.Heisenberg
