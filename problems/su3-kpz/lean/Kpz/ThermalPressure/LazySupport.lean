import Kpz.ThermalPressure.LazyLeft
import Kpz.ThermalCurrent.VertexShiftPhysical
import Kpz.ThermalCurrent.VertexShiftLag
import Kpz.ThermalRegister.CutCenterSeries

/-!
# How the finite cut translation changes support
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}

omit [Nonempty α] [NeZero d] in
lemma local_mono (hm : m ≤ r) : localHalf α d false n m ≤ localHalf α d false n r := by
  rintro X ⟨ha,hb⟩
  refine ⟨ha,fun b i hi => hb b i ?_⟩
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi ⊢ <;> omega

omit [Nonempty α] [NeZero d] in
lemma register_mem (Q : Matrix α α ℂ) :
    Train.register d Q n ∈ localHalf α d false n r :=
  ⟨fun i hi => Middle.aux n 0 Q true i hi,
    Middle.aux n r Q⟩

omit [Nonempty α] [NeZero d] in
lemma local_one : (1 : Joint α d (edges n+1)) ∈ localHalf α d false n r :=
  ⟨fun i _ => (SU α i).comm_one,fun _ => separated_one⟩

omit [Nonempty α] in
lemma physical_half (R : Gate α d) {v : Loc d} (hv : v ∈ leftLocal d) :
    Half false (n+2) (physicalLeft R v n) := by
  apply Half.turn
  · apply Half.site
    intro i hi
    change n+2 ≤ i.val at hi
    exact comm_toMat (v := (v : Hs d)) (Λ:=Set.Iic 0) hv _ _ (by simp; omega)
  · exact fun i hi => R.SU_comm_Uk i.isLt (n+2) hi

lemma physical_local (R : Gate α d) {v : Loc d} (hv : v ∈ leftLocal d) :
    ∃ r : ℕ, ∀ᶠ n in atTop, physicalLeft R v n ∈ localHalf α d false n r := by
  obtain ⟨r,hr⟩ := (physicalLeft_site R v).support
  exact ⟨r,hr.mono fun n h => ⟨physical_half R hv, h⟩⟩

omit [Nonempty α] in
lemma local_advance (hr : 1 ≤ r) (h : A ∈ localHalf α d false n (r+1)) :
    Middle n r (advanceJoint α d _ A) := by
  intro b j hj
  by_cases hz : j.val = 0
  · have hh := advance_away (h.1 (Fin.last (edges n))
      (show n+2 ≤ edges n from by unfold edges; omega))
    rw [advance_last,show (0:Fin (edges n+1)) = j from Fin.ext hz.symm] at hh
    exact hh
  let i : Fin (edges n+1) := ⟨j.val-1,by omega⟩
  have hi : i.val+1 = j.val := Nat.sub_add_cancel (by omega)
  rw [←advance_at hi]
  apply advance_away
  cases b
  · exact h.2 false i (show i.val < n+1-(r+1) from by
      change j.val < n+1-r at hj
      omega)
  · exact h.1 i (show n+2 ≤ i.val from by
      change n+1+r+1 ≤ j.val at hj
      omega)

/- Forward translation takes a left observable of radius r+1 into
the two-sided window of radius r. Only one site can cross the cut. -/
omit [Nonempty α] in
lemma local_next (R : Gate α d) (hr : 1 ≤ r) (h : A ∈ localHalf α d false n (r+1)) :
    Middle n r (advanceCut R n A) := by
  have hv := Middle.vertex (n:=n) R hr
  rw [advanceCut,turnBy,conjTranspose_conjTranspose]
  exact (hv.adjoint.mul (local_advance hr h)).mul hv

end HalfLine

end Kpz.ThermalPressure

