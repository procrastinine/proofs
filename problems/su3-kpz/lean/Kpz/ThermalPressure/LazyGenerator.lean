import Kpz.ThermalPressure.LazySeparated

/-!
# Rotation of a uniformly supported train endpoint
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

open Kpz.Yangian.Mixed Kpz.ThermalCurrent.Reach Block

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

variable {q : One d} {Q : Matrix α α ℂ}

/- The action of a simultaneous rotation on a single embedded gate. -/
omit [Nonempty α] [NeZero d] in
lemma on_vertex (Q : Matrix α α ℂ) (q : One d) (i : Fin n) (Z : PairM α (Fin d)) :
    adM (pair Q (sumSpin q n)) (thA i Z) = thA i (adM (pair Q q) Z) := by
  have ht : Commute (siteHom α _ (∑ j ∈ Finset.univ.erase i, loc j q)) (thA i Z) := by
    rw [map_sum]
    exact Commute.sum_left _ _ _ fun j hj =>
      commute_siteHom_thA (loc_comm_eu (Finset.mem_erase.mp hj).1 q) _
  rw [sumSpin,← Finset.add_sum_erase _ _ (Finset.mem_univ i),ad_apply,ad_apply,
    Mixed.pair,Mixed.pair,map_add,map_sub,map_mul,map_mul,map_add,thA_aux,thA_site,← add_assoc,
    Matrix.add_mul,Matrix.mul_add,ht.eq,add_sub_add_right_eq_sub]

omit [Nonempty α] [NeZero d] in
lemma row_prefix (h : Commute R.R (pair Q q)) (k : ℕ) (hk : k ≤ n) :
    Commute (R.Uk k) (pair Q (sumSpin q n)) := by
  have hh (i : Fin n) : Commute (R.Rg i) (pair Q (sumSpin q n)) := by
    have he := on_vertex Q q i R.R
    rw [ad_eq_zero h.symm.eq,map_zero,ad_apply,sub_eq_zero] at he
    exact he.symm
  induction k with
  | zero => exact Commute.one_left _
  | succ k ih =>
    rw [R.Uk_succ (by omega)]
    exact (hh _).mul_left (ih (by omega))

omit [Nonempty α] in
lemma free_rotation (Q : Matrix α α ℂ) (hq : η.Conserves q) (n : ℕ) :
    Commute (free η α n) (pair Q (sumSpin q (n+1))) := by
  refine Commute.add_right (aux_site_comm _ _).symm ?_
  exact (show Commute _ _ from η.HZ_comm_total hq 0 (n+1)).map (siteHom α _)

lemma commute_slide {ι : Type} [Fintype ι] [DecidableEq ι] {H X Y Z G : Matrix ι ι ℂ}
    (h : SemiconjBy G (H+X) (H+Y)) (hu : Commute G Z) (hh : Commute H Z) :
    SemiconjBy G (adM Z X) (adM Z Y) := by
  have he := congrArg (adM Z) h.eq
  rw [ad_mul,ad_mul,ad_eq_zero hu.symm.eq,Matrix.zero_mul,zero_add,
    Matrix.mul_zero,add_zero,map_add,map_add,ad_eq_zero hh.symm.eq,zero_add,zero_add] at he
  exact he

lemma rotate_ends (h : T.FixedEnds) (hc : ConservedRotations η R P A)
    (hg : AdjointGap R A U) (i : Fin N) (n : ℕ) :
    Commute (T.C n false) (pair (A i) (sumSpin (P i) (n+1))) := by
  obtain ⟨X,hX⟩ := h
  let D (b : Bool) := adM (pair (A i) (P i)) (X b)
  have ht (l : ℕ) : SemiconjBy R.Ug (thA (endSite false l) (D false))
      (thA (endSite true l) (D true)) := by
    have he := commute_slide (T.slide l)
      (sweep_commutes (hc.rotates i) (l+1)) (free_rotation _ (hc.conserved i) l)
    change SemiconjBy (R.Ug (r:=l+1)) (adM (pair (A i) (sumSpin (P i) (l+1))) (T.C l false))
      (adM (pair (A i) (sumSpin (P i) (l+1))) (T.C l true)) at he
    rw [hX,hX,on_vertex,on_vertex] at he
    exact he
  obtain ⟨W,hW,hD,_⟩ := endpoints R (X:=D false) (Y:=D true) (ht 0) (ht 1)
  have hz := hg.silent_commutator hc i hW hD
  rw [hX]
  have hf := on_vertex (A i) (P i) (endSite false n) (X false)
  rw [hz,map_zero,ad_apply,sub_eq_zero] at hf
  exact hf.symm

lemma centre_rotates (h : T.FixedEnds) (hc : ConservedRotations η R P A)
    (hg : AdjointGap R A U) (i : Fin N) (n : ℕ) :
    Commute (T.centre n) (pair (A i) (sumSpin (P i) (edges n+1))) := by
  have hu := row_prefix (R:=R) (Q:=A i) (q:=P i) (hc.rotates i) (n+2)
    (show n+2 ≤ edges n+1 by unfold edges; omega)
  have hw := (free_rotation (A i) (hc.conserved i) (edges n)).add_left
    (rotate_ends h hc hg i (edges n))
  exact (hu.mul_left hw).mul_left (comm_conjTranspose_of_unitary (R.Uk_unitary _).2 hu)

end HalfLine

end Kpz.ThermalPressure

