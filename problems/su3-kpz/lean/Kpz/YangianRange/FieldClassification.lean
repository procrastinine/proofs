import Kpz.YangianRange.FreeFlow

/-!
# Classification with a field on a site admitting a rational square

No invariance is imposed on the original interaction. For general
endpoint corrections the result identifies the bulk coefficients
and requires invariance of the remainder. For free restrictions
there is no endpoint condition. The expansion is then an equality
of operators on every interval, with unique field and coefficients.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy Periodic

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v w w' : Fin N → ℝ} {c g : Flows}

lemma Free.field_agreement (hf : Free F) (hz : ntr (F 1) = 0)
    {D : ∀ n, Obs d (n+2)} {Y : One d} (hy : ntr Y = 0) :
    Ends (fun L => F L - sumSpin Y L - combination D L c) ↔
      ∀ L, F L = sumSpin Y L + freeFlow D L c := by
  have h : ntr (F 1 - sumSpin Y 1) = 0 := by
    rw [sumSpin,Fin.sum_univ_one,ntr_sub,hz,ntr_loc,hy,sub_zero]
  rw [freeFlow.exact_iff (hf.sub (Free.field hy)) h]
  exact forall_congr' fun L => by rw [sub_eq_iff_eq_add,add_comm]

namespace Density

variable (Q : RationalSquare V)

lemma expansion_spin (he : ∀ L, F L = sumSpin (V.act w) L + freeFlow (Density Q) L c) :
    ∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L) := by
  exact Eventually.of_forall fun L => by
    rw [he,add_sub_cancel_left]
    exact freeFlow.invariant (invariant Q) L c

lemma expansion_test (hm : Commute (V.act w) (V.act v))
    (he : ∀ L, F L = sumSpin (V.act w) L + freeFlow (Density Q) L c) : PairTest V F v := by
  rw [← pair_sub_field hm]
  have e : (fun L => F L - sumSpin (V.act w) L) = (fun L => freeFlow (Density Q) L c) :=
    funext fun L => by rw [he,add_sub_cancel_left]
  rw [e]
  exact freeFlow.pair Q c v

theorem expansion_unique (hv : V.act v ≠ 0)
    (he : ∀ L, F L = sumSpin (V.act w) L + freeFlow (Density Q) L c)
    (he' : ∀ L, F L = sumSpin (V.act w') L + freeFlow (Density Q) L g) :
    w = w' ∧ c = g := by
  have hw := unique_field hv (expansion_spin Q he) (expansion_spin Q he')
  subst w'
  refine ⟨rfl,freeFlow.unique (family Q hv).top ?_⟩
  exact fun L => add_left_cancel ((he L).symm.trans (he' L))

theorem field_iff (hv : V.act v ≠ 0) (he : Ends (fun L => F L - interval A L))
    (hh : Aᴴ = A) (hz : ntr A = 0) :
    PairTest V F v ↔ ∃! w : Fin N → ℝ,
      Commute (V.act w) (V.act v) ∧
      (∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L)) ∧
      ∃! c : Flows, width c ≤ m+1 ∧
        Ends (fun L => F L - sumSpin (V.act w) L - combination (Density Q) L c) := by
  constructor
  · intro ht
    obtain ⟨w,B,hm,hb,ht',_,hr,hs⟩ := ht.remove_field hv he hh hz
    have hv' : v ≠ 0 := fun h => hv (h.symm ▸ V.act_zero)
    exact ⟨w,⟨hm,hr.invariant,(pair_iff Q hv hr hb ht' hv').mp hs⟩,
      fun _ h => unique_field hv h.2.1 hr.invariant⟩
  rintro ⟨_,⟨hm,hi,_,⟨_,hc⟩,_⟩,_⟩
  exact (pair_sub_field hm).mp (hc.combination_test hi v)

theorem free_iff (hv : V.act v ≠ 0) (ha : FreeInteraction A F) :
    PairTest V F v ↔ ∃! t : (Fin N → ℝ) × Flows,
      Commute (V.act t.1) (V.act v) ∧ width t.2 ≤ m+1 ∧
      ∀ L, F L = sumSpin (V.act t.1) L + freeFlow (Density Q) L t.2 := by
  constructor
  · intro ht
    obtain ⟨w,⟨hm,_,c,⟨hw,hc⟩,_⟩,_⟩ :=
      (field_iff Q hv ha.ends ha.herm ha.canonical.trace).mp ht
    have h := (ha.free.field_agreement ha.one (V.ntr_act w)).mp hc
    refine ⟨(w,c),⟨hm,hw,h⟩,?_⟩
    rintro ⟨w',g⟩ ⟨_,_,h'⟩
    exact Prod.ext (expansion_unique Q hv h' h).1 (expansion_unique Q hv h' h).2
  rintro ⟨_,⟨hm,_,h⟩,_⟩
  exact expansion_test Q hm h

end Density
end Kpz.Yangian.Range
