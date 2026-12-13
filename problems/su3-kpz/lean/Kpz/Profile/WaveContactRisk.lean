import Kpz.Profile.WaveContactEdge
import Kpz.Profile.JetRisk
import Kpz.Profile.WaveContactDecay

/-!
# Error from changing height or width by one

At width s the chance of changing the height is at most d²/s².
Multiplying that probability by the change of order s²/d leaves
a linear dependence on the number of colours, including at the two
end rows.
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


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]


open Jet Scatter.Cell

variable {A} {k : ℝ}

omit [IsMarkovKernel κ] in
lemma vertical_energy (hh : A.HeightControl k) (he : A.EdgeControl k)
    (i : RowIndex d) (hs : d ≤ i.2+1) (u : ℝ) (a : ℕ)
    (ha : a+1 = height i.1 ∨ height i.1+1 = a) :
    (∫ z, ‖A.extended (k,z) a (i.2+1) u - A.F (k,z) i u‖^2 ∂κ k) ≤
      80000/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2 := by
  unfold height at ha
  by_cases hb : a = 0 ∨ d ≤ a
  · simp_rw [A.extended_boundary _ (a := a) (s := i.2+1)
      (u := u) (by omega),norm_sub_rev (1:ℂ)]
    exact he i hs (by have := row_height_lt i; omega) u
  let j : Fin (d-1) := ⟨a-1,by omega⟩
  have hj : j.val+1 = a := by unfold j; dsimp; omega
  have hj' (z : Ω) : A.extended (k,z) a (i.2+1) u = A.F (k,z) (j,i.2) u := by
    rw [←hj]
    exact A.extended_index _ (j,i.2) _
  simp_rw [hj']
  rcases ha with ha|ha
  · exact (hh (j,i.2) i.1 hs (by dsimp; omega) u).2
  simp_rw [norm_sub_rev (A.F _ (j,i.2) _)]
  exact (hh i j hs (by omega) u).2

omit [IsMarkovKernel κ] in
lemma horizontal_energy (hw : A.WidthControl k) (i : RowIndex d) (hs : 2*d ≤ i.2+1)
    (u : ℝ) (n : ℕ) (hm : n = i.2+1-1 ∨ n = i.2+1+1) :
    (∫ z, ‖A.extended (k,z) (height i.1) n u - A.F (k,z) i u‖^2 ∂κ k) ≤
      800000*d*Dk k^2*((i.2:ℝ)+1+|u|)^2*log (2*((i.2:ℝ)+1)) := by
  rcases hm with rfl|rfl
  · rcases i with ⟨a,m⟩
    change 2*d ≤ m+1 at hs
    have hd := NeZero.pos d
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp only [Nat.add_sub_cancel,height,
      show ∀ z, A.extended (k,z) (a.val+1) (m+1) u =
        A.F (k,z) (a,m) u from fun z => A.extended_index _ (a,m) _]
    have hh := (hw (a,m) (m+1) (by dsimp; omega) (Nat.le_succ _) le_rfl u u).2
    simp only [Nat.cast_succ,add_sub_cancel_left,max_self,sub_self,abs_zero,add_zero,
      one_pow,mul_one] at hh ⊢
    have hl : 0 ≤ log (2*((m:ℝ)+1)) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact hh.trans (by gcongr <;> linarith)
  simp only [height,show ∀ z, A.extended (k,z) (i.1.val+1) (i.2+1+1) u =
      A.F (k,z) (i.1,i.2+1) u from fun z => A.extended_index _ (i.1,i.2+1) _]
  simp_rw [norm_sub_rev (A.F _ (i.1,i.2+1) _)]
  simpa only [Nat.cast_succ,add_sub_cancel_left,max_self,sub_self,abs_zero,add_zero,one_pow,mul_one]
    using (hw i (i.2+1) (by omega) (Nat.le_succ _) le_rfl u u).2

theorem uniform_risk (hw : A.WidthControl k) (hh : A.HeightControl k)
    (he : A.EdgeControl k) (i : RowIndex d) (hs : 2*d ≤ i.2+1) (u : ℝ) :
    let s := (i.2:ℝ)+1
    Integrable (fun z => A.risk (k,z) i u) (κ k) ∧
      (∫ z, A.risk (k,z) i u ∂κ k) ≤ 1760000*d*Dk k^2*(s+|u|)^2*log (2*s) := by
  intro s
  let r := verticalWeight d (height i.1) (i.2+1)
  let Y := Dk k^2 * (s+|u|)^2
  let H := 800000*d*Y*log (2*s)
  let V := 80000/d*s^2*Y
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hs' : d ≤ i.2+1 := by omega
  have hl : 1 ≤ log (2*s) := Angle.contact_log
    (by unfold s; exact_mod_cast S.two_le.trans hs')
  have hr : 0 ≤ r := (weight_mem i).1
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr (weight_mem i).2
  have hc : r*s^2 ≤ (d:ℝ)^2 := weight_cost i
  have hV : r*V ≤ 80000*d*Y := calc
    _ = 80000/d*Y*(r*s^2) := by unfold V; ring
    _ ≤ 80000/d*Y*(d:ℝ)^2 := by gcongr
    _ = _ := by field_simp
  have hH : 0 ≤ H := by
    unfold H
    have : 0 ≤ log (2*s) := by linarith
    positivity
  have hp := height_pos i.1
  obtain ⟨hint,hmix⟩ := mix_integral i (g := fun z a n =>
    ‖A.extended (k,z) a n u - A.F (k,z) i u‖^2) (A.risk_integrable k i u)
  refine ⟨hint,hmix.le.trans ?_⟩
  have hv (a : ℕ) (ha : a+1 = height i.1 ∨ height i.1+1 = a) :=
    (vertical_energy hh he i hs' u a ha).trans_eq (show _ = V by unfold V Y s; ring)
  have hb (n : ℕ) (hn : n = i.2+1-1 ∨ n = i.2+1+1) :=
    (horizontal_energy hw i hs u n hn).trans_eq (show _ = H by unfold H Y s; ring)
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (hb _ (.inl rfl)) (hb _ (.inr rfl))) hr')
    (mul_le_mul_of_nonneg_left (add_le_add (hv (height i.1-1) (by omega))
      (hv _ (.inr rfl))) hr)).trans ?_
  have h' : r*(H+H) ≥ 0 := by positivity
  have hlog := le_mul_of_one_le_right (show 0 ≤ (d:ℝ)*Y by positivity) hl
  change (1-r)*(H+H)+r*(V+V) ≤ _
  rw [show 1760000*d*Dk k^2*(s+|u|)^2*log (2*s) =
    1760000*(d:ℝ)*Y*log (2*s) by unfold Y; ring]
  unfold H at *
  linarith only [hV,h',hlog]


end Continuation
end JointRows
end Kpz.Profile.Cut
