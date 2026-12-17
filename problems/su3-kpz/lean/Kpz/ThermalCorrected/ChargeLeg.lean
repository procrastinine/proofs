import Kpz.ThermalCorrected.PhysicalPowers
import Kpz.ThermalState.MarkEstimate

/-!
# Partial spin with an arbitrary boundary interaction

The test for the incoming charge uses the spin of the register
and the physical interval together. For an outgoing row the
register term can be omitted as soon as the interaction acts
strictly beyond the cut. No range bound depending on the current
wave is needed for these identities.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

variable {q : One d} {X : Joint α d (edges n+1)} {k : ℝ}
    {i : ℕ → Fin (edges n)} {T : M α}

def partialSpin (q : One d) (T : M α) (x : Fin (edges n)) :=
  auxHom α _ T + siteHom α _ (leftWave q x)

def compatible (X : Joint α d (edges n+1)) (q : One d) (T : M α)
    (i : ℕ → Fin (edges n)) (N : ℕ) : Prop :=
  ∀ a < N, Commute X (partialSpin q T (i a))

def chargeWave (q : One d) (T : M α) (i : ℕ → Fin (edges n)) (N : ℕ) (k : ℝ) :=
  plane k N (fun a => partialSpin q T (i a))

def currentWave (α : Type) [Fintype α] [DecidableEq α] (η : Bond d) (q : One d)
    (i : ℕ → Fin (edges n)) (N : ℕ) (k : ℝ) :=
  plane k N (indexOp α (density η q) i)

omit [Nonempty α] in
theorem compatible.outgoing
    (h : ∀ a < N, ∀ y : Fin (edges n+1), y.val ≤ (i a).val →
      Commute X (siteHom α _ (loc y q))) : compatible X q 0 i N := by
  intro a ha
  rw [partialSpin,map_zero,zero_add,leftWave_eq,Kpz.Yangian.left,map_sum]
  apply Commute.sum_right
  intro y hy
  rw [mem_Iio,Fin.lt_def,Fin.val_succ] at hy
  exact h _ ha y (by omega)

omit [Nonempty α] in
theorem compatible.incoming
    (hs : Commute X (auxHom α _ T + siteHom α _ (∑ y : Fin (edges n+1), loc y q)))
    (h : ∀ a < N, ∀ y : Fin (edges n+1), (i a).val < y.val →
      Commute X (siteHom α _ (loc y q))) : compatible X q T i N := by
  intro a ha
  rw [partialSpin,leftWave_eq,Kpz.Yangian.left]
  let s := Iio (i a).succ
  have he : Commute X (siteHom α _ (∑ y ∈ sᶜ, loc y q)) := by
    rw [map_sum]
    apply Commute.sum_right
    intro y hy
    simp only [s,mem_compl,mem_Iio,Fin.lt_def,Fin.val_succ] at hy
    exact h _ ha y (by omega)
  rw [← sum_add_sum_compl s (fun y => loc y q),map_add,← add_assoc] at hs
  simpa only [add_sub_cancel_right] using hs.sub_right he

omit [Nonempty α] in
theorem compatible.derivative (h : compatible X q T i N) (hc : η.Conserves q)
    (k : ℝ) :
    spinDeriv (free η α (edges n)+X) (chargeWave q T i N k) =
      -currentWave α η q i N k := by
  have he (a : ℕ) (ha : a < N) :
      spinDeriv (free η α (edges n)+X) (partialSpin q T (i a)) =
        -indexOp α (density η q) i a := by
    rw [spinDeriv,add_mul,mul_add,(h a ha).eq,add_sub_add_right_eq_sub]
    rw [partialSpin,free,Matrix.add_mul,Matrix.mul_add,
      aux_site_comm,add_sub_add_left_eq_sub,← map_mul,← map_mul,← map_sub,
      ← map_smul]
    rw [show Complex.I • _ = -place (i a) (density η q) from
      left_derivative hc (density_eq η q) _,map_neg]
    rfl
  rw [chargeWave,currentWave,plane,plane,spinDeriv,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,smul_comm]
  exact (congrArg (ph k (a:ℤ) • ·) (he a (mem_range.mp ha))).trans (smul_neg _ _)

omit [Nonempty α] in
theorem outgoing_norm (q : One d) (i : ℕ → Fin (edges n)) (N : ℕ) (k : ℝ) :
    ‖chargeWave q (0:M α) i N k‖ ≤ N*(‖q‖*(↑(edges n+1):ℝ)) := by
  rw [chargeWave,plane]
  refine (norm_sum_le_of_le _ (n:=fun _ => ‖q‖*(↑(edges n+1):ℝ)) ?_).trans_eq (by simp)
  intro a _
  rw [norm_smul,norm_ph,one_mul,partialSpin,map_zero,zero_add,leftWave_eq,Kpz.Yangian.left]
  exact (norm_siteHom _ _).trans (Kpz.ThermalState.Block.norm_loc_sum _ _)

end Kpz.ThermalTransport.FiniteRow

