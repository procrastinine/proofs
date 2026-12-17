import Kpz.YangianRange.Rotate

/-!
# Equivalent finite-range densities

A shorter density can be padded with spectator spins to reach a common
width. The free restriction then changes by a fixed end operator. When
the interaction is invariant, its two separate corrections are themselves
invariant, so the same equivalence holds after taking the commutator with
the ordered spin.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A B : Obs d (m+1)} {F G' : ∀ L, Obs d L}

/-- The interval sum gives the specified interaction up to fixed
boundary corrections. The interaction and density are Lie invariant. -/
structure Represents (V : Rep G (Fin d)) (A : Obs d (m+1))
    (F : ∀ L, Obs d L) : Prop where
  spin : SpinInvariant V A
  invariant : ∀ᶠ L in atTop, SpinInvariant V (F L)
  ends : Ends (fun L => F L - interval A L)

lemma interval_invariant (ha : SpinInvariant V A) (L : ℕ) : SpinInvariant V (interval A L) := by
  intro a
  exact Commute.sum_left _ _ _ fun i hi =>
    pad_invariant (by have := mem_range.mp hi; omega) ha a

lemma separated_zero {U W : Obs d m} (h : ntr U = 0)
    (hl : 2*m ≤ L) (he : padL d 0 L 0 m U + padL d 0 L (L-m) m W = 0) :
    U = 0 ∧ W = 0 := by
  have z := ms_eq_zero.mpr he
  have h₁ : Before (L-m) (padL d 0 L 0 m Uᴴ) := (pad_before _).weaken (by omega)
  rw [ms_add,ms_pad (by omega),ms_pad (by omega),← Kpz.Experiment.pad_adjoint,
    ntr_separate h₁ (pad_after W),ntr_pad (by omega),ntr_conjTranspose,h,
    star_zero,zero_mul,Complex.zero_re,mul_zero,add_zero] at z
  exact ⟨ms_eq_zero.mp (by linarith [ms_nonneg U,ms_nonneg W]),
    ms_eq_zero.mp (by linarith [ms_nonneg U,ms_nonneg W])⟩

theorem Ends.spin (he : Ends F) (ha : ∀ᶠ L in atTop, SpinInvariant V (F L)) :
    ∃ (k : ℕ) (U W : Obs d k), SpinInvariant V U ∧ SpinInvariant V W ∧
      ∀ᶠ L in atTop, F L = padL d 0 L 0 k U + padL d 0 L (L-k) k W := by
  obtain ⟨k,U,W,h⟩ := he
  obtain ⟨L,hL,hA,hl⟩ := (h.and (ha.and (eventually_ge_atTop (2*k)))).exists
  have hc (a : Fin N) : adM (sumSpin (V.T a) k) U = 0 ∧ adM (sumSpin (V.T a) k) W = 0 := by
    have hh := ad_eq_zero (hA a).symm.eq
    rw [hL,map_add,sumSpin_ad (by omega),sumSpin_ad (by omega)] at hh
    exact separated_zero (ad_trace _ _) hl hh
  exact ⟨k,U,W,fun a => (show Commute _ U from sub_eq_zero.mp (hc a).1).symm,
    fun a => (show Commute _ W from sub_eq_zero.mp (hc a).2).symm,h⟩

namespace Represents

lemma self (ha : SpinInvariant V A) : Represents V A (interval A) :=
  ⟨ha,Eventually.of_forall (interval_invariant ha),
    Ends.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm)⟩

lemma add (ha : Represents V A F) (hb : Represents V B G') :
    Represents V (A+B) (fun L => F L + G' L) := by
  refine ⟨fun a => (ha.spin a).add_left (hb.spin a),?_,?_⟩
  · filter_upwards [ha.invariant,hb.invariant] with L h k a
    exact (h a).add_left (k a)
  exact (ha.ends.add hb.ends).congr (Eventually.of_forall fun L => by rw [interval_add]; abel)

lemma sub (ha : Represents V A F) (hb : Represents V B G') :
    Represents V (A-B) (fun L => F L - G' L) := by
  refine ⟨fun a => (ha.spin a).sub_left (hb.spin a),?_,?_⟩
  · filter_upwards [ha.invariant,hb.invariant] with L h k a
    exact (h a).sub_left (k a)
  exact (ha.ends.sub hb.ends).congr (Eventually.of_forall fun L => by rw [interval_sub]; abel)

lemma smul (ha : Represents V A F) (z : ℂ) :
    Represents V (z • A) (fun L => z • F L) := by
  refine ⟨fun a => (ha.spin a).smul_left z,?_,?_⟩
  · filter_upwards [ha.invariant] with L h a
    exact (h a).smul_left _
  exact (ha.ends.smul z).congr (Eventually.of_forall fun L => by rw [interval_smul,smul_sub])

lemma extend (ha : Represents V A F) : Represents V (prefixPad A) F := by
  refine ⟨pad_invariant (by omega) ha.spin,ha.invariant,?_⟩
  have hZ : Ends (fun L => padL d 0 L (L-(m+1)) (m+1) A) :=
    ⟨m+1,0,A,Eventually.of_forall fun L => by rw [map_zero,zero_add]⟩
  apply (ha.ends.add hZ).congr
  filter_upwards [eventually_ge_atTop (m+1)] with L hL
  rw [prefix_interval A hL]
  abel

lemma ordered_ends (ha : Represents V A F) (v : Fin N → ℝ) :
    Ends (fun L => adM (F L) (ordered V (V.act v) L) -
      interval (adM A (ordered V (V.act v) (m+1))) L) := by
  have ht : ∀ᶠ L in atTop, SpinInvariant V (F L - interval A L) := by
    filter_upwards [ha.invariant] with L hl a
    exact (hl a).sub_left (interval_invariant ha.spin L a)
  obtain ⟨k,U,W,hu,hw,h⟩ := ha.ends.spin ht
  refine ⟨k,adM U (ordered V (V.act v) k),adM W (ordered V (V.act v) k),?_⟩
  filter_upwards [h,eventually_ge_atTop k] with L hL hl
  rw [← ordered_interval A ha.spin v L,← ordered_pad (by omega) hu v,← ordered_pad (by omega) hw v,
    ad_apply,ad_apply,ad_apply,ad_apply,sub_eq_iff_eq_add.mp hL]
  noncomm_ring

end Represents
end Kpz.Yangian.Range
