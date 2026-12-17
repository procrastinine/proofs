import Kpz.ThermalState.MarkCurrent
import Kpz.Yangian.Reflected
import Kpz.ThermalRegister.CurrentEntry

/-!
# Vanishing of every additive one-site term in the current test

A reflection about the central bond of an even interval preserves
an arbitrary sum of translates of a one-site matrix. It changes the
sign of the current. The renewal expansion of this exact zero gives
the marked cancellation. The one-site matrix needs no transformation
law under the Lie algebra.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

lemma trims_additive (he : η.h = toCfg h) (hi : Invariant V h)
    (v : Fin N → ℝ) (X : One d) :
    Trims V (η.jcur2 (V.act v)) (sumSpin X) where
  dropRight {P Q i} hp _ h := by
    rw [pairing_head _ _ P Q h,split_spin,Matrix.mul_add,← front_mul,Matrix.mul_add,
      ntr_add,tensor_front _ _ _ Q.normalized,tensor_front_back,hp.current he hi v h,
      zero_mul,add_zero]
    rfl
  dropLeft {P Q i} _ hq h := by
    rw [pairing_tail _ _ P Q h,split_spin,Matrix.mul_add,← back_mul,Matrix.mul_add,
      ntr_add,(commute_parts _ _).symm.eq,tensor_front_back,hq.current he hi v h,
      mul_zero,zero_add,tensor_back _ _ _ P.normalized]
    rfl

omit [NeZero d] in
lemma rv_weight (H : Obs d n) (β : ℝ) :
    rv (Kpz.ThermalState.weight H β) = Kpz.ThermalState.weight (rv H) β := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (revC n (d:=d))
  have hc : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have hh := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) φ hc (β • -H)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Obs d n)).symm ▸ edist_lt_top _ _)
  rw [← Complex.coe_smul,map_smul,map_neg,Complex.coe_smul] at hh
  exact hh

lemma rv_current {q : One d} (hr : rv η.h = η.h) (hc : η.Conserves q) :
    rv (η.jcur2 q) = -(η.jcur2 q) := by
  rw [Bond.jcur2,rv_smul,rv_sub,rv_mul,rv_mul,rv_loc,hr,← smul_neg]
  apply congrArg (Complex.I • ·)
  have he : η.h * (loc 0 q + loc 1 q) = (loc 0 q + loc 1 q) * η.h := hc
  rw [Matrix.mul_add,Matrix.add_mul,← sub_eq_zero,add_sub_add_comm] at he
  exact eq_neg_of_add_eq_zero_left he

lemma reflection_zero {q : One d} (hr : rv η.h = η.h) (hc : η.Conserves q)
    (X : One d) (β : ℝ) (n : ℕ) :
    gibbs (η.HZ 0 (n+n+2)) β
      (padL d 0 (n+n+2) n 2 (η.jcur2 q) * sumSpin X (n+n+2)) = 0 := by
  have hspin : rv (sumSpin X (n+n+2)) = sumSpin X (n+n+2) := by
    simp only [sumSpin,rv_sum,rv_loc]
    exact sum_rev (fun i => loc i X)
  let B := Kpz.ThermalState.weight (η.HZ 0 (n+n+2)) β *
    (padL d 0 (n+n+2) n 2 (η.jcur2 q) * sumSpin X (n+n+2))
  have he := trace_rv B
  unfold B at he
  rw [rv_mul,rv_weight,Bond.rv_HZ hr,rv_mul,hspin,rv_padL (by omega),
    show n+n+2-2-n = n by omega,rv_current hr hc,map_neg,Matrix.neg_mul,Matrix.mul_neg,
    trace_neg] at he
  rw [gibbs,neg_eq_self.mp he,zero_div]

lemma marked_additive (he : η.h = toCfg h) (hi : Invariant V h)
    (hr : rv η.h = η.h) (v : Fin N → ℝ) (X : One d) (β : ℝ) (S : Scale (Z η β)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) *
      markedPair η β (η.jcur2 (V.act v)) (sumSpin X) m) 0 := by
  let L := law η β S
  let A := η.jcur2 (V.act v)
  let F := onChain η β A (sumSpin X)
  have hg := (trims_additive he hi v X).sees he hi β
  have hs : Summable (fun m => (L.markRaw m:ℂ) * Mark.eval F m) :=
    L.integrable (k:=1) (C:=‖A‖*‖X‖) fun m => by
      rw [show F = onChain η β A (sumSpin X) by rfl,markedPair_eq]
      exact markedPair_norm η β A (spin_norm X) m
  have hf : Tendsto (fun n => L.allPieces F n (n+n+2)) atTop (𝓝 ((L.c:ℂ)*0)) := by
    rw [mul_zero]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp only [L,F,A,pieces_pairing,reflection_zero hr (invariant_conserves he hi v),mul_zero]
  have hm := L.marked_sum hg hs tendsto_id tendsto_id hf
  exact hm.congr_fun fun m => by rw [markedPair_eq]

lemma reflection_of_test (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V h σ (V.act y)) : rv η.h = η.h := by
  rw [he,rv_toCfg,flip_swap,ht.swap hi hy hσ]

end Kpz.ThermalRegister.Response

