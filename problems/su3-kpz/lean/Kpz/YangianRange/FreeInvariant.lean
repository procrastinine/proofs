import Kpz.YangianRange.FreeRestriction

/-!
# A bulk symmetry acts on every free restriction

If a freely restricted Hamiltonian differs from an invariant
Hamiltonian only at the ends, each of its spin derivatives is
also freely restricted and supported at the ends. A probe placed
far from both ends then shows that the derivative vanishes on
every finite interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {F H : ∀ L, Obs d L}

lemma Ends.variation (he : Ends F) (Y : One d) : Ends (fun L => adM (F L) (sumSpin Y L)) := by
  obtain ⟨k,U,W,h⟩ := he
  refine ⟨k,adM U (sumSpin Y k),adM W (sumSpin Y k),?_⟩
  filter_upwards [h,eventually_ge_atTop k] with L hL hk
  rw [hL,ad_skew,map_add,sumSpin_ad (by omega),sumSpin_ad (by omega),ad_skew U,ad_skew W,
    map_neg,map_neg,neg_add]

lemma Free.centered_ends (hf : Free F) (hz : ∀ n, ntr (F n) = 0) (he : Ends F) (n : ℕ) :
    F n = 0 := by
  obtain ⟨k,U,W,h⟩ := he
  obtain ⟨L,hL,hl⟩ := (h.and (eventually_ge_atTop (n+2*k))).exists
  let X := padL d 0 L k n (F n)ᴴ
  have hx : ntr X = 0 := by
    rw [show X = _ from rfl,ntr_pad (by omega),ntr_conjTranspose,hz,star_zero]
  have hleft : ntr (X * padL d 0 L 0 k U) = 0 := by
    rw [ntr_mul_comm,ntr_separate ((pad_before U).weaken (by omega)) (pad_after (F n)ᴴ),
      hx,mul_zero]
  have hright : ntr (X * padL d 0 L (L-k) k W) = 0 := by
    rw [ntr_separate ((pad_before (F n)ᴴ).weaken (by omega)) (pad_after W),hx,zero_mul]
  apply ms_eq_zero.mp
  rw [ms,← hf (show k+n ≤ L by omega),hL,Matrix.mul_add,ntr_add,hleft,hright,add_zero]
  rfl

theorem Free.invariant (hf : Free F) (he : Ends (fun L => F L - H L))
    (hi : ∀ᶠ L in atTop, SpinInvariant V (H L)) (n : ℕ) : SpinInvariant V (F n) := by
  intro b
  apply sub_eq_zero.mp
  refine (hf.variation (V.T b)).centered_ends (fun L => ad_trace ..) ?_ n
  apply (he.variation (V.T b)).congr
  filter_upwards [hi] with L hL
  rw [Coproduct.ad_sub,ad_eq_zero (hL b).eq,sub_zero]

lemma Free.invariant_all (hf : Free F) (hi : ∀ᶠ L in atTop, SpinInvariant V (F L)) :
    ∀ n, SpinInvariant V (F n) :=
  hf.invariant (Ends.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm)) hi

end Kpz.Yangian.Range
