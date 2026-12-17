import Kpz.YangianRange.CompactImage
import Kpz.ThermalCurrent.VertexTraceRotate

/-!
# Simultaneous invariance of a canonical density

Removing a difference of translates makes the trace over the first
site vanish. The only such density that sums to a boundary term is
zero. Every on-site symmetry of the interaction therefore commutes
with this choice of density exactly.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A B : Obs d (m+1)} {F : ∀ L, Obs d L}

def Canonical (A : Obs d (m+1)) : Prop := (siteMU (0:Fin (m+1))).ptr A = 0

lemma Canonical.unique (hc : Canonical A) (hd : Difference A) : A = 0 := by
  by_contra hn
  obtain ⟨_,hp,h⟩ := linear_growth hc (Y:=interval A)
    (Ends.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm)) hn
  exact hp.not_ge (hd.ends.small.not_linear h)

omit [NeZero d] in
lemma Canonical.sub (ha : Canonical A) (hb : Canonical B) : Canonical (A-B) := by
  change _ = 0
  rw [MU.ptr_sub,show (siteMU (0:Fin (m+1))).ptr A = 0 from ha,
    show (siteMU (0:Fin (m+1))).ptr B = 0 from hb,sub_zero]

omit [NeZero d] in
lemma Canonical.star (hc : Canonical A) : Canonical Aᴴ := by
  unfold Canonical at *
  rw [← MU.ptr_conjTranspose _ (siteMU_star _),hc,conjTranspose_zero]

lemma Canonical.onsite (hc : Canonical A) (Y : One d) :
    SiteSymmetry A Y ↔ Commute A (sumSpin Y (m+1)) := by
  constructor
  · intro hs
    have hh : Canonical (adM A (sumSpin Y (m+1))) := by
      unfold Canonical at *
      rw [ad_skew,MU.ptr_neg,← ThermalCurrent.Sparse.trace_generator,hc,map_zero,neg_zero]
    exact sub_eq_zero.mp (hh.unique hs)
  intro h
  unfold SiteSymmetry
  rw [ad_eq_zero h.eq]
  exact Difference.zero

lemma density_change (C : Obs d m) (Y : One d) :
    adM (A - coboundary d m C) (sumSpin Y (m+1)) =
      adM A (sumSpin Y (m+1)) + coboundary d m (adM (sumSpin Y m) C) := by
  rw [ad_skew,map_sub,total_coboundary,ad_skew _ A,neg_sub,sub_neg_eq_add]
  exact add_comm _ _

lemma normalize_hermitian (hh : Aᴴ = A) (hz : ntr A = 0) :
    ∃ C : Obs d m, let T := A - coboundary d m C
                   Tᴴ = T ∧ ntr T = 0 ∧ Canonical T := by
  obtain ⟨C,hC,ht⟩ := normalize A hz
  let T := A - coboundary d m C
  have hc : Canonical T := ht
  have hs : Tᴴ = A - coboundary d m Cᴴ := by
    simp only [T,conjTranspose_sub,hh,coboundary_apply,suffixPad,prefixPad,
      Kpz.Experiment.pad_adjoint]
  have hd : Difference (Tᴴ - T) := by
    refine ⟨C-Cᴴ,by rw [ntr_sub,ntr_conjTranspose,hC,star_zero,sub_zero],?_⟩
    rw [hs,show T = A - coboundary d m C from rfl,map_sub]
    abel
  refine ⟨C,sub_eq_zero.mp ((hc.star.sub hc).unique hd),?_,hc⟩
  rw [ntr_sub,hz,coboundary_trace,sub_zero]

lemma Ends.canonical (he : Ends (fun L => F L - interval A L)) (hh : Aᴴ = A) (hz : ntr A = 0) :
    ∃ B : Obs d (m+1), Bᴴ = B ∧ ntr B = 0 ∧ Canonical B ∧
      Ends (fun L => F L - interval B L) := by
  obtain ⟨C,hb,ht,hc⟩ := normalize_hermitian hh hz
  exact ⟨_,hb,ht,hc,normalized_ends he C⟩

lemma Represents.canonical (ha : Represents V A F) (hh : Aᴴ = A) (hz : ntr A = 0) :
    ∃ B : Obs d (m+1), Bᴴ = B ∧ ntr B = 0 ∧ Canonical B ∧ Represents V B F := by
  obtain ⟨C,hb,ht,hc⟩ := normalize_hermitian hh hz
  refine ⟨_,hb,ht,hc,?_,ha.invariant,normalized_ends ha.ends C⟩
  intro a
  apply (hc.onsite _).mp
  unfold SiteSymmetry
  rw [density_change,ad_eq_zero (ha.spin a).eq,zero_add]
  exact ⟨_,ad_trace ..,rfl⟩

end Kpz.Yangian.Range
