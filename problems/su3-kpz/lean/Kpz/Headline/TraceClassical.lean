import Kpz.Headline.TraceLineLimit
import Kpz.Headline.TraceWeakPacket
import Kpz.Profile.WaveUniformClassical
import Kpz.Profile.WaveUniformBoard

/-!
# One-line tests of the limiting law

The rank-one sector of the rectangular isometry uses the same Haar
measure as the angular construction. Consequently the compact law
gives both the exact classical test and continuity of the coordinate
in the rapidity variable.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n m : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}

open Angular.RankOne

lemma lineLaw_eq (d : ℕ) [NeZero d] : lineLaw d = orbitLaw (firstBlock d 1) := by
  have hp : basePlane d = firstBlock d 1 := by
    apply Subtype.ext
    ext i j
    change ((Angular.frame _ * (Angular.frame _)ᴴ) : Matrix (Fin d) (Fin d) ℂ) i j = _
    simp only [Angular.frame,Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,
      Matrix.submatrix_apply,id_eq,Matrix.one_apply,firstBlock,Matrix.diagonal_apply,
      Fin.ext_iff,Fin.val_castLE,Fin.val_zero]
    split_ifs <;> simp_all
  rw [lineLaw,hp]

variable [NeZero (d-1)] {Y : Type*} [MeasurableSpace Y] {D : Cut Y}
  {F : Y → Fin (d-1) → ℝ × ℝ → ℂ}

theorem Isometry.classical (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1) :
    Angular.RankOne.Classical D.ν (fun y => F y 0) Q := by
  intro m s L M hn hs hw T hT
  let a : Fin m → Fin (d-1) := fun _ => 0
  have hsep : Separated s (L++M) := hn.imp (fun h => hs.ne h)
  have he := h m a s L M hn hs hw
  have hu' : orderPlanes (height ∘ a) L M d hsep = T :=
    Reorders.unique hsep (orderPlanes_spec _ _ _ hsep) hT
  have hν : planeLaws d (height ∘ a) = fun _ => lineLaw d := by
    funext i
    rw [lineLaw_eq]
    rfl
  rw [planeCost_eq _ _ _ _ hsep,hu',classicalCost,hν] at he
  unfold classicalCost
  have hv : distance F a s L M = fun y => ‖side F a s L y-side F a s M y‖^2 :=
    funext (distance_side hu a s hn)
  rw [hv] at he
  exact he

theorem Isometry.regular (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hm : ∀ i z, Measurable (fun y => F y i z)) (hd : 2 ≤ d) :
    Regular D.ν (fun y => F y 0) :=
  ⟨fun y => hu y 0,hm 0,fun _ hr v => h.line_continuous hu hd hr v⟩

end Kpz.Headline.Static
