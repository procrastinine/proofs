import Kpz.Profile.WavePhysicalSpace

/-!
# Unitarity and commutation with the opposite orientation

The arbitrary-rapidity finite channels give commuting symmetric-power
rows. Their two-sided localization makes both the tracial and the
fibre rows unitary. The same argument with the rectangular interchange
covers all heights.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Kpz.Rows.Finite

variable {s t r : ℕ}

lemma symmetric_channel (s : ℕ) (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).TcU Y = Finite.Tu s u Finset.univ Y := by
  have he : (symGate s u).Ug = UGu (d := d) (r := r) s u Finset.univ := by
    unfold Gate.Ug UGu
    rw [Rg_fun_eq_Rop,List.filter_eq_self.mpr (fun _ _ => by simp)]
    rfl
  rw [Gate.TcU,Finite.Tu,he]

theorem symmetric_commute (d s t : ℕ) [NeZero d] (u v : ℝ) :
    Commute (symGate (d := d) s u).Trow (symGate t v).Trow := by
  refine Trow_comm_of_TcU _ _ fun r Y => ?_
  simp only [symmetric_channel]
  exact rows_commute u v Finset.univ Y

lemma commute_adjoint {T V : Hs d →L[ℂ] Hs d} (hu : V ∈ unitary (Hs d →L[ℂ] Hs d))
    (h : Commute T V) : Commute T (ContinuousLinearMap.adjoint V) := by
  change T * star V = star V * T
  calc
    T * star V = (star V * V) * T * star V := by rw [hu.1,one_mul]
    _ = star V * (T * V) * star V := by rw [mul_assoc (star V) V T,h.eq]
    _ = star V * T := by rw [← mul_assoc,mul_assoc (star V * T),hu.2,mul_one]

theorem symmetric_rows_unitary (hd : 2 ≤ d) (hs : 1 ≤ s) (u : ℝ) :
    (symGate (d := d) s u).Trow ∈ unitary (Hs d →L[ℂ] Hs d) ∧
      (∀ k, (symGate (d := d) s u).Tf k ∈ unitary (Kf d →L[ℂ] Kf d)) ∧
      ∀ t v, Commute (symGate (d := d) t v).Trow (symGate s u).TrowA := by
  obtain ⟨_,_,h⟩ := symmetric_real_localization hd
  exact ⟨(h s hs u).tracial,(h s hs u).fibre,fun t v =>
    commute_adjoint (h s hs u).tracial (symmetric_commute d t s v u)⟩

theorem rectangular_rows_unitary (hS : IsDefiningSU S) (i : RowIndex d) (u : ℝ) :
    rectangularRows S hS i u ∈ unitary (Hs d →L[ℂ] Hs d) ∧
      (∀ k, fibOp (rectangularRows S hS i u) k ∈ unitary (Kf d →L[ℂ] Kf d)) ∧
      ∀ j v, Commute (rectangularRows S hS j v)
        (ContinuousLinearMap.adjoint (rectangularRows S hS i u)) := by
  have hu := rectangular_unitary hS i u
  refine ⟨hu,?_,fun j v => commute_adjoint hu (rectangular_commute hS j i v u)⟩
  obtain ⟨α,_,_,_,G,_,h⟩ := rectangularRows_real S hS i
  rw [(h u).1]
  exact (h u).2.fibre

end Kpz.Profile.Cut
