import Kpz.YangianRange.Independent
import Kpz.YangianRange.RowSupport

/-!
# A weak test for a difference of translates

To detect a nonzero density it suffices to pair its sum with a single
translate in the interior. Choose a representative with zero partial
trace on the first site. Every other translate is orthogonal and the
two telescoping end terms are orthogonal as well.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A T : Obs d (m+1)} {F : ∀ L, Obs d L}

lemma read_translate (ht : (siteMU (0:Fin (m+1))).ptr T = 0)
    (ho : o + m < L) :
    ntr ((padL d 0 L o (m+1) T)ᴴ * interval T L) =
    ntr ((padL d 0 L o (m+1) T)ᴴ * padL d 0 L o (m+1) T) := by
  rw [interval,Finset.mul_sum,ntr_sum,sum_eq_single_of_mem o (mem_range.mpr (by omega))]
  intro j hj hj'
  have := mem_range.mp hj
  rcases lt_or_gt_of_ne hj' with h|h
  · rw [← conjTranspose_conjTranspose (padL d 0 L j (m+1) T),← conjTranspose_mul,
      ntr_conjTranspose,left_orthogonal ht (by omega) h,star_zero]
  exact left_orthogonal ht (by omega) h

def WeakEnd (F : ∀ L, Obs d L) : Prop :=
  ∃ k : ℕ, ∀ᶠ L in atTop, ∀ i : Fin L, k ≤ i.val → i.val+k < L →
    ∀ X : Obs d L, Row.Interior k X → (siteMU i).ptr X = 0 → ntr (Xᴴ * F L) = 0

lemma Ends.weak (he : Ends F) : WeakEnd F := by
  obtain ⟨k,U,W,he⟩ := he
  refine ⟨k,?_⟩
  filter_upwards [he] with L hL i hl hr X _ hx
  rw [hL]
  exact ntr_orth hx (MU.comm_add _ (pad_before U i (by omega)) (pad_after W i (by omega)))

omit [NeZero d] in
lemma WeakEnd.sub {G' : ∀ L, Obs d L} (hf : WeakEnd F) (hg : WeakEnd G') :
    WeakEnd (fun L => F L - G' L) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨k+j,?_⟩
  filter_upwards [hk,hj] with L hf hg i hl hr X hx hp
  rw [Matrix.mul_sub,ntr_sub,hf i (by omega) (by omega) X (hx.weaken (by omega)) hp,
    hg i (by omega) (by omega) X (hx.weaken (by omega)) hp,sub_zero]

theorem WeakEnd.zero (hw : WeakEnd (interval T))
    (ht : (siteMU (0:Fin (m+1))).ptr T = 0) : T = 0 := by
  obtain ⟨k,hk⟩ := hw
  obtain ⟨L,hL,h⟩ := (hk.and (eventually_ge_atTop (2*k+m+1))).exists
  let i : Fin L := ⟨k,by omega⟩
  have hi : i.val = k := rfl
  have hq : Row.Interior k (padL d 0 L k (m+1) T) :=
    ⟨pad_after _,(pad_before _).weaken (by omega)⟩
  have hp : (siteMU i).ptr (padL d 0 L k (m+1) T) = 0 := by
    rw [ptr_pad (by omega) 0 _ (by simp [hi]),ht,map_zero]
  have hz := hL i hi.ge (by omega) _ hq hp
  rw [read_translate ht (by omega)] at hz
  apply ms_eq_zero.mp
  rw [← ms_pad (by omega : k + (m+1) ≤ L),ms,hz,Complex.zero_re]

theorem WeakEnd.difference (hw : WeakEnd (interval A)) (ht : ntr A = 0) : Difference A := by
  obtain ⟨B,hb,h⟩ := normalize A ht
  have hf : WeakEnd (interval (A - coboundary d m B)) := by
    rw [show interval (A - coboundary d m B) =
      (fun L => interval A L - interval (coboundary d m B) L) from funext (interval_sub _ _)]
    exact hw.sub (coboundary_ends B).weak
  exact ⟨B,hb,sub_eq_zero.mp (hf.zero h)⟩

end Kpz.Yangian.Range
