import Kpz.YangianRange.Cancel

/-!
# Scalar parts of invariant site and bond densities

Irreducibility makes an invariant one-site density scalar. A partial
trace preserves invariance, so both one-site marginals of an invariant
bond are scalar as well. Centering the bond does not change its
commutator on any interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {X : Obs d 1} {h : Obs d 2} {A : Two d} {F : ∀ L, Obs d L}

lemma scalar_one (hi : SpinInvariant V X) : X = ntr X • 1 := by
  let Y := X - ntr X • (1 : Obs d 1)
  have he (a : Fin N) : adM (loc 0 (V.T a)) Y = 0 := by
    have hh := (hi a).symm.eq
    rw [sumSpin,Fin.sum_univ_one] at hh
    unfold Y
    rw [map_sub,map_smul,ad_eq_zero hh,
      ad_apply,Matrix.mul_one,Matrix.one_mul,sub_self,smul_zero,sub_zero]
  apply sub_eq_zero.mp
  change Y = 0
  have hp : ntr (dropLeft Y) = 0 := by
    unfold Y
    rw [dropLeft_trace,ntr_sub,ntr_smul,ntr_one,mul_one,sub_self]
  rw [← MU.ptr_of_comm _ (local_central he),ptr_left,empty_eq_zero hp,map_zero]

lemma topPart_bond (hi : SpinInvariant V h) : topPart h = h - ntr h • 1 := by
  have ha : occupied 0 h = h - ntr h • 1 := by
    rw [occupied_apply,ptr_left,scalar_one (spin_dropLeft hi),dropLeft_trace,map_smul,
      Kpz.Experiment.pad_identity (by omega)]
  have hb := spin_dropRight (spin_occupied hi 0)
  rw [topPart,endsPart_apply,occupied_apply (Fin.last 1),ptr_right,scalar_one hb,
    dropRight_trace,ha,ntr_sub,ntr_smul,ntr_one,mul_one,sub_self,zero_smul,map_zero,sub_zero]

omit [NeZero d] in
lemma spin_cfg : SpinInvariant V (toCfg A) ↔ Invariant V A := by
  have e (a : Fin N) : sumSpin (V.T a) 2 =
      toCfg (V.T a ⊗ₖ 1 + 1 ⊗ₖ V.T a) := by
    rw [sumSpin,Fin.sum_univ_two,toCfg_add,toCfg_kron_one,toCfg_one_kron]
  constructor
  · intro h a
    apply (reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg _ = toCfg _
    rw [toCfg_mul,toCfg_mul,← e]
    exact (h a).eq
  intro h a
  rw [commute_iff_eq,e,← toCfg_mul,← toCfg_mul,h a]

lemma centered_interval (hi : SpinInvariant V h) (L : ℕ) :
    interval (topPart h) L = interval h L - (((L-1:ℕ):ℂ) * ntr h) • 1 := by
  rw [topPart_bond hi,interval_sub,interval_smul]
  have ei : interval (1:Obs d 2) L = ((L-1:ℕ):ℂ) • (1:Obs d L) := by
    rw [interval,sum_congr rfl (g:=fun _ => (1:Obs d L)) (fun i h =>
      Kpz.Experiment.pad_identity (by have := mem_range.mp h; omega) 0),
      sum_const,card_range,Nat.cast_smul_eq_nsmul]
  rw [ei,smul_smul,mul_comm]

lemma InteriorCommutes.center (hc : InteriorCommutes F (interval h)) (hi : SpinInvariant V h) :
    InteriorCommutes F (interval (topPart h)) := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,?_⟩
  filter_upwards [hk] with L hL i hl hr Q
  rw [centered_interval hi,map_sub,map_smul,ad_apply _ 1,Matrix.mul_one,Matrix.one_mul,
    sub_self,smul_zero,sub_zero]
  exact hL i hl hr Q

theorem Represents.balanced {A : Obs d (m+2)} (ha : Represents V A F)
    (hi : SpinInvariant V h) (hc : InteriorCommutes F (interval h)) :
    Balanced (topPart h) (topPart A) :=
  balanced_of_interior (topPart_full h) ha.ends (hc.center hi)

end Kpz.Yangian.Range
