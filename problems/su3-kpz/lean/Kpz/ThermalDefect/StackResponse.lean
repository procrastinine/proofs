import Kpz.ThermalDefect.StackCoeff

/-!
# Compatibility of the incoming perturbation with multiplication

The identity proved here concerns matrices of one cell. Hence it
is valid before a thermal trace or a large-volume limit is taken.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


variable {R : Gate κ d} {K : ℝ → Term κ d}

omit [NeZero d] [NeZero m] in
lemma encode_first (κ : Type) [Fintype κ] [DecidableEq κ] (U : PairM ι (Cfg d m)) :
    encodeRegister (ι × κ) d m (eA2 κ U) = gA κ (encodeRegister ι d m U) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
  rw [encode_entry, eA2_apply, gA_apply, encode_entry]

omit [NeZero d] [NeZero m] in
lemma encode_second (ι : Type) [Fintype ι] [DecidableEq ι] (U : PairM κ (Cfg d m)) :
    encodeRegister (ι × κ) d m (eB2 ι U) = gB ι (encodeRegister κ d m U) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
  rw [encode_entry, eB2_apply, gB_apply, encode_entry]

omit [NeZero d] in
lemma endpoint_add {E : ℝ → Term ι d} (Q : RationalSquare V) (m : ℕ) [NeZero m] :
    Probe.endpoint Q m (fun t => F t + E t) =
    fun t => Probe.endpoint Q m F t + Probe.endpoint Q m E t := by
  funext t
  simp only [Probe.endpoint, Probe.stopped, Probe.moved, map_add, Ad_add]

omit [NeZero d] in
lemma endpoint_smul (Q : RationalSquare V) (m : ℕ) [NeZero m] (z : ℂ) :
    Probe.endpoint Q m (fun t => z • F t) = z • Probe.endpoint Q m F := by
  funext t
  simp only [Probe.endpoint, Probe.stopped, Probe.moved, Ad, map_smul, Matrix.smul_mul,
    Matrix.mul_smul, Pi.smul_apply]
  exact map_smul (ptrAL.comp (Probe.split ι (Fin d) d m).toLinearMap) z _

omit [NeZero d] in
theorem response_add {E : ℝ → Term ι d} (Q : RationalSquare V) (m : ℕ) [NeZero m]
    (c : Flows) (hf : Smooth F) (he : Smooth E) :
    response Q m (fun z => F z + E z) c = response Q m F c + response Q m E c := by
  rw [response,response,response,← map_add,← Finset.sum_add_distrib]
  refine congrArg (encodeRegister ι d m) (Finset.sum_congr rfl fun n _ => ?_)
  simp only [coefficient,endpoint_add,
    iteratedDeriv_fun_add (smooth_at (Probe.smooth_endpoint Q hf) n 0)
      (smooth_at (Probe.smooth_endpoint Q he) n 0), smul_add]

omit [NeZero d] in
lemma response_smul (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows)
    (hf : Smooth F) (z : ℂ) :
    response Q m (fun t => z • F t) c = z • response Q m F c := by
  rw [response,response,← map_smul,Finset.smul_sum]
  refine congrArg (encodeRegister ι d m) (Finset.sum_congr rfl fun n _ => ?_)
  rw [coefficient,endpoint_smul,
    iteratedDeriv_const_smul (smooth_at (Probe.smooth_endpoint Q hf) n 0), coefficient,
    smul_comm z, smul_comm z]

theorem response_behind (h : Intertwines Q R K) (hf : Smooth F) (hc : width c ≤ m) :
    response Q m (behind K F) c =
      (gB ι (cellGate R m).R)ᴴ * gA κ (response Q m F c) * gB ι (cellGate R m).R := by
  rw [response,response,map_sum,map_sum,map_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [coefficient_behind h hf (show n < m from by have := width_le.mp hc n hn; omega)]
  simp only [← Complex.coe_smul (c n), Ad,conjTranspose_conjTranspose,map_smul,map_mul,encodeRegister_star,
    encode_first,encode_second,Matrix.smul_mul,Matrix.mul_smul,cellGate]

lemma unit_inverse {A : Type} [Fintype A] [DecidableEq A] {U : Mat A} (h : Uᴴ * U = 1) :
    Ring.inverse U = Uᴴ := by
  have hu : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᴴ,mul_eq_one_comm.mp h⟩
  calc
    _ = (Uᴴ * U) * Ring.inverse U := by rw [h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, Ring.mul_inverse_cancel _ hu, Matrix.mul_one]

theorem response_stack (h : Intertwines Q R K) (hf : Smooth F) (hh : Smooth H)
    (hc : width c ≤ m) :
    response Q m (fun z => incoming (F z) (K z) (H z)) c =
    incoming (response Q m F c) (cellGate R m).R (response Q m H c) := by
  have eq : (fun z => incoming (F z) (K z) (H z)) =
      fun z => gB ι (H z) + behind K F z := by
    funext z
    rw [incoming, behind, Ad, unit_inverse (h.unitary z), conjTranspose_conjTranspose,
      gB_conjTranspose]
  have hs : Smooth (fun z => gB ι (H z)) :=
    smooth_linear ((gB ι).toLinearMap.restrictScalars ℝ) hh
  rw [eq,response_add Q m c hs (behind_smooth h.smooth hf),
    response_right ι Q hh hc,response_behind h hf hc,incoming,
    unit_inverse (cellGate R m).unit_left,gB_conjTranspose]

end Kpz.ThermalDefect
