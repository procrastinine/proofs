import Kpz.Yangian.MixedInterchange
import Kpz.Yangian.QuadraticTrain
import Kpz.Yangian.RapidityLimit
import Kpz.ThermalCurrent.VertexQuadraticAlphabet

/-!
# Quadratic gates as rows with scalar commutant

The linear and constant coefficients recover both spin multiplets.
Thus the scalar joint commutant of T and J suffices even when T alone
preserves several inequivalent summands.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open Kpz.ThermalTransport.Auxiliary
open scoped Kronecker

namespace Kpz.ThermalCurrent.Quadratic

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {N d s t : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

variable (P : Quadratic V α s h)

lemma mixed_leading :
    Mixed.leading V P.T (Complex.I * ((h:ℂ)/2)) = Complex.I • P.W := by
  simp only [Mixed.leading,W,shift,coupling,auxHom_apply,siteHom_apply,
    ← mul_kronecker_mul,mul_one,one_mul,smul_add,smul_smul,add_comm]

lemma expand_L (x : ℝ) :
    P.L x = P.L 0 + (x:ℂ) • Complex.I • P.W + (x:ℂ)^2 • 1 := by
  unfold L
  push_cast
  module

lemma L_diff : P.L 1 - P.L 0 = Complex.I • P.W + 1 := by
  rw [P.expand_L 1,Complex.ofReal_one,one_pow,one_smul,one_smul]
  abel

lemma L_scale (x : ℝ) : P.L x = (r s h x : ℂ) • (P.gate x).R := by
  exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (r_pos s P.pos x).ne') _).symm

lemma L_right (x : ℝ) : P.L x * (P.L x)ᴴ = ((r s h x : ℂ)^2) • 1 := by
  rw [P.L_scale x,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,(P.gate x).unit_right,smul_smul,sq]

lemma separates_coupling (hv : 0 < V.cT) {X : Mat α} {U : Fin N → Mat α}
    (hm : Commute (auxHom α _ X) (coupling V U)) (a : Fin N) :
    Commute X (U a) := by
  have e := read_ad (V:=V) X a (coupling V U)
  rw [ad_eq_zero hm.eq,map_zero,contract_coupling,map_smul] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_left (Complex.ofReal_ne_zero.mpr hv.ne'))

lemma separate_W (hv : 0 < V.cT) {X : Mat α}
    (hc : ∀ x, Commute (auxHom α _ X) (P.L x)) :
    Commute (auxHom α _ X) P.W ∧ ∀ a, Commute X (P.T a) := by
  have he := ad_eq_zero ((hc 1).sub_right (hc 0)).eq
  rw [P.L_diff,map_add,map_smul,ad_apply _ 1,mul_one,one_mul,sub_self,add_zero] at he
  have hw := (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  refine ⟨sub_eq_zero.mp hw,?_⟩
  rw [W,shift,map_add,map_smul,ad_apply _ 1,mul_one,one_mul,sub_self,smul_zero,add_zero] at hw
  exact separates_coupling hv (sub_eq_zero.mp hw)

lemma L_simple (hv : 0 < V.cT) : Mixed.ScalarComm (Mixed.entries P.L) := by
  intro X hx
  have hc (x) : Commute (auxHom α _ X) (P.L x) := by
    apply Mixed.ext_entry
    intro i j
    rw [Mixed.entry_aux_mul,Mixed.entry_mul_aux]
    exact (hx (x,i,j)).eq
  obtain ⟨hw,ht⟩ := P.separate_W hv hc
  apply P.connected X ht
  apply separates_coupling hv
  have he := ad_eq_zero (hc 0).eq
  rw [L,map_add,map_sub,map_smul,map_smul,ad_eq_zero (hw.pow_right 2).eq,
    ad_apply _ 1,mul_one,one_mul,sub_self,smul_zero,smul_zero,sub_zero,zero_add,
    map_smul,map_sub,map_smul,ad_eq_zero hw.eq,smul_zero,zero_sub,smul_neg,neg_eq_zero] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left Complex.I_ne_zero)

def asRow (hv : 0 < V.cT) : Mixed.Row V α where
  L := P.L
  T := P.T
  herm := P.hermT
  c := Complex.I * ((h:ℂ)/2)
  expansion x := by rw [P.mixed_leading,P.expand_L x]
  symmetry x a := P.L_total x a
  unit x := ⟨_,P.L_left x,P.L_right x⟩
  simple := P.L_simple hv

variable [Nonempty α] [Nonempty β] [NeZero d] (Q : RationalSquare V)

omit [Nonempty β] in
theorem physical_exchange (x y : ℝ) : Mixed.RTT (P.L x) (P.L y) (Q.R (y-x)) := by
  have h := P.braid Q 0 (-x) (-y)
  rw [zero_sub,neg_neg,zero_sub,neg_neg,neg_sub_neg] at h
  rw [P.L_scale x,P.L_scale y]
  exact Mixed.RTT.smul h _ _

theorem common_exchange (D : Quadratic V β t h) (hv : 0 < V.cT) (Q : RationalSquare V) :
    (P.asRow hv).CommonExchange (D.asRow hv) Q.R :=
  ⟨P.physical_exchange Q,D.physical_exchange Q,Q.tendsto_neg⟩

end Kpz.ThermalCurrent.Quadratic
