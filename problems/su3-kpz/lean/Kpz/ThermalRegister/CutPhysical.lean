import Kpz.ThermalRegister.CutSupport
import Kpz.ThermalTransport.CurrentMean

/-!
# Physical operators at a cut

Undoing the left sweep sends the two physical embeddings to the
original observable and the full sweep. This identity puts their
covariance in exactly the form used for a physical transfer operator.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Filter
open scoped Topology

lemma reflected_site {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Joint α d n →ₐ[ℂ] Joint ι d n)
    (hs : ∀ A, f (siteHom α _ A) = siteHom ι _ A)
    (hi : ∀ X, ‖f X‖ = ‖X‖)
    {X : Joint α d n} {j : Fin n} (h : (SU ι j).Comm (f X)) : (SU α j).Comm X := by
  intro a b
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hi,map_sub,map_mul,map_mul,SU_E,hs]
  exact norm_eq_zero.mpr (sub_eq_zero.mpr (h a b))

variable [NeZero d]

def physicalLeft (R : Gate α d) (v : Loc d) : CutSeries α d :=
  fun n => turnBy (R.Uk (n+2)) (siteBox α n v)

def physicalRight (R : Gate α d) (v : Loc d) : CutSeries α d :=
  fun n => turnBy (tailRow R (n+2))ᴴ (siteBox α n v)

variable [Nonempty α]

lemma physical_site (v : Loc d) : LocalCut (fun n => siteBox α n v) := by
  obtain ⟨r,hr⟩ := v.2
  refine ⟨⟨r,Eventually.of_forall fun n b j hj => comm_siteHom_of ?_⟩,
    ⟨(d:ℝ)^(2*r+1) * ‖v‖,?_⟩⟩
  · cases b
    · exact (fixed_central hr n).2 j hj
    · exact (fixed_central hr n).1 j hj
  filter_upwards [eventually_ge_atTop r] with n hn
  exact (norm_siteHom _ _).trans (by simpa using (show Supported v r from hr).op_norm n 0 (by omega))

lemma physicalLeft_site (R : Gate α d) (v : Loc d) : LocalCut (physicalLeft R v) := by
  have he (n : ℕ) : includeLeft R (n+2) (siteBox Unit n v) = eB2 Unit (physicalLeft R v n) := by
    rw [physicalLeft,includeLeft_apply,← turnBy_right,siteBox,siteBox,eA2_site,eB2_site]
  obtain ⟨⟨r,hr⟩,⟨B,hB⟩⟩ := (physical_site (α:=Unit) v).left R
  refine ⟨⟨r,?_⟩,⟨B,?_⟩⟩
  · filter_upwards [hr] with n h
    rw [he n] at h
    exact fun b j hj => reflected_site (eB2 Unit) eB2_site (norm_eB2_eq Unit) (h b j hj)
  · simpa only [he,norm_eB2_eq] using hB

lemma physicalRight_site (R : Gate α d) (v : Loc d) : LocalCut (physicalRight R v) := by
  have he (n : ℕ) : includeRight R (n+2) (siteBox Unit n v) = eA2 Unit (physicalRight R v n) := by
    rw [physicalRight,includeRight_apply,← turnBy_left,eA2_conjTranspose,siteBox,siteBox,
      eA2_site,eB2_site]
  obtain ⟨⟨r,hr⟩,⟨B,hB⟩⟩ := (physical_site (α:=Unit) v).right R
  refine ⟨⟨r,?_⟩,⟨B,?_⟩⟩
  · filter_upwards [hr] with n h
    rw [he n] at h
    exact fun b j hj => reflected_site (eA2 Unit) eA2_site (norm_eA2_eq Unit) (h b j hj)
  · simpa only [he,norm_eA2_eq] using hB

variable [Nonempty γ]

lemma physical_left_stack (R : Gate α d) (S : Gate γ d) (v : Loc d) (n : ℕ) :
    physicalLeft (R.stack S) v n = includeLeft S (n+2) (physicalLeft R v n) := by
  rw [physicalLeft,physicalLeft,includeLeft_apply,head_stack,← turnBy_comp,← turnBy_left,siteBox,
    siteBox,eA2_site]

omit [Nonempty α] [Nonempty γ] in
lemma physical_right_stack (R : Gate α d) (S : Gate γ d) (v : Loc d) (n : ℕ) :
    physicalRight (R.stack S) v n = includeRight R (n+2) (physicalRight S v n) := by
  rw [physicalRight,physicalRight,includeRight_apply,tail_stack,conjTranspose_mul,
    ← turnBy_comp,← turnBy_right,eB2_conjTranspose,siteBox,siteBox,eB2_site]

omit [Nonempty α] in
lemma physical_middle (R : Gate α d) (S : Gate γ d) (v : Loc d) (n : ℕ) :
    includeRight R (n+2) (physicalLeft S v n) =
      includeLeft S (n+2) (physicalRight R v n) := by
  have hu := left_unit (γ:=γ) (tail_unit (n:=edges n+1) R (n+2)).1
  have he := unitary_commute hu (mul_eq_one_comm.mp hu) (tail_head R S (n+2))
  rw [physicalLeft,physicalRight,includeRight_apply,includeLeft_apply,← turnBy_right,
    ← turnBy_left,eA2_conjTranspose,siteBox,siteBox,eA2_site,eB2_site,turnBy_comm he]

lemma physical_incoming (R : Gate α d) (v : Loc d) (n : ℕ) :
    turnBy (R.Uk (n+2))ᴴ (physicalRight R v n) = fullSweep R v n := by
  rw [physicalRight,turnBy_comp,← conjTranspose_mul,tail_mul R (by unfold edges; omega),
    turnBy,Matrix.conjTranspose_conjTranspose]
  rfl

end Auxiliary
end Kpz.ThermalTransport
