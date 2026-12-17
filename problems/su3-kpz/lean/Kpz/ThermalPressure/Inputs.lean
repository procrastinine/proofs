import Kpz.ThermalPressure.Jet

/-!
# Passing a one-site jet estimate through arbitrary finite hierarchy couplings
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

omit [NeZero d] [Nonempty α] in
lemma transfer_sub (L : Line Q m) (t : ℝ) (X Y : Fin m → Term α d) :
    transferPair L t X - transferPair L t Y = transferPair L t (X-Y) := by
  simp only [transferPair,map_sub,smul_sub]
  abel

omit [Nonempty α] in
lemma transfer_trace (L : Line Q m) (t : ℝ) {X : Fin m → Term α d}
    (hx : ∀ j, ptrA (X j) = 0) :
    ptrA (transferPair L t X) = 0 ∧ ptrA (registerMap α Q m L.b X) = 0 := by
  have ha := registerMap_traceless Q (Nat.le_of_succ_le L.base) X hx
  have hb := registerMap_traceless Q (Nat.le_of_succ_le L.direction) X hx
  exact ⟨by rw [transferPair,Rows.ptrA_add,Rows.ptrA_smul,ha,hb,smul_zero,add_zero],hb⟩

lemma JetBound.approx {T : Fin N → Mat α} {X : Fin m → Term α d} (h : JetBound m i w T V X D)
    (hD : 0 < D) (L : Line Q m) (t : ℝ)
    (hK : 4 * (2 * rateCost L t * D) ≤ scale i w) (hs : 4 ≤ scale i w) :
    Approximation
      (transferPair L t X) (registerMap α Q m L.b X)
      (principal i w T (offset (endSpin Q m L.a) (endSpin Q m L.b) t))
      (principal i w T (endSpin Q m L.b))
      (2 * rateCost L t * D * magnitude i w) (scale i w)⁻¹ := by
  have hc := rateCost_pos L t
  have hm := magnitude_pos i w
  have hz := zero_lt_one.trans_le (scale_one i w)
  have ht := transfer_trace L t h.traceless
  have he : principal i w T (offset (endSpin Q m L.a) (endSpin Q m L.b) t) =
      transferPair L t (headJet m i w T V) := by
    rw [principal_offset,transferPair,register_principal Q (Nat.le_of_succ_le L.base),
      register_principal Q (Nat.le_of_succ_le L.direction)]
  rw [he,←register_principal Q (Nat.le_of_succ_le L.direction)]
  refine ⟨by positivity,large _ (by positivity) hK,by positivity,?_,
    transfer_trace L t h.centered,ht,?_,?_⟩
  · rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hs
  · exact ((rate_bound L t _).trans (mul_le_mul_of_nonneg_left h.main hc.le)).trans_eq (by ring)
  · rw [transfer_sub,←map_sub]
    exact ((rate_bound L t _).trans (mul_le_mul_of_nonneg_left h.error hc.le)).trans_eq (by ring)

lemma dir_eq (R : SpectralRow Q) (L : Line Q m) (hw : Strip.inside w) :
    dirTerm (R.curve L) w = registerMap R.Aux Q m L.b (fieldJet m R.U w) :=
  centred_entrance Q R.gate.toHolomorphic (Nat.le_of_succ_le L.direction) hw

lemma base_eq (R : SpectralRow Q) (L : Line Q m) (t : ℝ) (hw : Strip.inside w) :
    baseTerm (R.curve L) t w = transferPair L t (fieldJet m R.U w) := by
  have he (X Y : Term R.Aux (d^m)) : centred (X + (t:ℂ) • Y) =
      centred X + (t:ℂ) • centred Y := by
    change centreMap _ _ _ = centreMap _ _ _ + (t:ℂ) • centreMap _ _ _
    rw [map_add,map_smul]
  erw [baseTerm,he]
  exact congrArg₂ (· + ·)
    (centred_entrance Q R.gate.toHolomorphic (Nat.le_of_succ_le L.base) hw)
    (congrArg ((t:ℂ) • ·) (dir_eq R L hw))

def RateBound (rows : RowIndex k → SpectralRow Q) (T : ∀ i, Fin N → Mat (rows i).Aux) (m : ℕ)
    [NeZero m] :=
  ∃ D W : ℝ, 0 < D ∧ ∀ i w, Strip.inside w → W ≤ scale i w →
    Near m i w (T i) V (rows i).U D

theorem RateBound.control {rows : RowIndex k → SpectralRow Q} {T : ∀ i, Fin N → Mat (rows i).Aux}
    (h : RateBound rows T m) (L : Line Q m) (t : ℝ) :
    ControlledEnds (fun i => (rows i).curve L) (endSpin Q m L.a) (endSpin Q m L.b) t T := by
  obtain ⟨D,W,hD,he⟩ := h
  have hc := rateCost_pos L t
  refine ⟨2*rateCost L t*D,max W (max (4*(2*rateCost L t*D)) 4),by positivity,?_⟩
  intro i w hw hs
  obtain ⟨hh,hs⟩ := max_le_iff.mp hs
  obtain ⟨hk,hs⟩ := max_le_iff.mp hs
  unfold Approximates
  erw [base_eq _ _ _ hw,dir_eq _ _ hw]
  exact (he i w hw hh).approx hD L t hk hs

end Kpz.ThermalPressure
