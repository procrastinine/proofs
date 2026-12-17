import Kpz.ThermalPressure.LazyTrajectory
import Kpz.ThermalPressure.JointAbel

/-!
# Weak tests of a compressed average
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
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}
variable {Q : Matrix α α ℂ} {v : Loc d} {x : G.form.H}

def advanceMap (R : Gate α d) (n : ℕ) : Joint α d (edges n+1) →⋆ₐ[ℂ] Joint α d (edges n+1) :=
  (turnHom (R.Rg (cutIndex n))ᴴ (by
    rw [conjTranspose_conjTranspose,(R.Rg_unitary _).2])).comp
    (advanceJoint α d _).toStarAlgHom

/-- A finite-volume family with a prescribed limiting matrix coefficient. -/
def Tested (T : Train η R) (G : GibbsLimit η β) (V : CutSeries α d)
    (x : G.form.H) (v : Loc d) : Prop :=
  Tendsto (fun n => covariance (T.centre n) (physicalLeft R v n) (V n) β)
    atTop (𝓝 ⟪G.form.embed v,x⟫_ℂ)

lemma transport_test (h : T.FixedEnds) (hv : LocalCut V)
    (hg : Tested T G V x (translate (-1) v)) :
    Tested T G (nextCut R V) (G.form.T 1 x) v := by
  have hz := transfer_covariance (H:=T.centre) (K:=T.centre)
    T.centre_herm T.centre_herm (advanceMap R) (fun ha => h.advance_expect β ha)
    hv (physicalLeft_site R (translate (-1) v)) hg
  have ht := advance_physical R (translate (-1) v)
  rw [← G.form.T_embed] at hz
  have he : ⟪G.form.T (-1) (G.form.embed v),x⟫_ℂ = ⟪G.form.embed v,G.form.T 1 x⟫_ℂ := by
    have hx := G.equilibrium.inner_T (-1) (G.form.embed v) x
    rw [neg_neg] at hx
    exact hx
  rw [he] at hz
  refine hz.congr' ?_
  filter_upwards [ht] with n hn
  change covariance (T.centre n) (nextCut R (physicalLeft R (translate (-1) v)) n)
    (nextCut R V n) β = _
  rw [hn,ThermalTransport.translate_add,add_neg_cancel,ThermalTransport.translate_zero]

lemma covariance_step (T : Train η R) (β : ℝ) (X : Joint α d (edges n+1))
    (hz : Z ∈ localHalf α d false n r) :
    covariance (T.centre n) Z (step T β n r X) β =
      (1/2:ℂ) * (covariance (T.centre n) Z X β +
        covariance (T.centre n) Z (advanceCut R n X) β) := by
  have ho := step_pair T β X (r:=r) local_one
  simp only [conjTranspose_one,Matrix.one_mul] at ho
  simp only [covariance,connected,step_pair _ _ _ hz,ho]
  ring

lemma advance_test (h : T.FixedEnds) (hv : LocalCut V)
    (hr : ∀ᶠ n in atTop, physicalLeft R v n ∈ localHalf α d false n r)
    (hg : Tested T G V x v) (hl : Tested T G V x (translate (-1) v)) :
    Tested T G (advanceStep T β r V) (Joint.meanShift G.equilibrium x) v := by
  have hz := transport_test h hv hl
  unfold Tested at hg hz ⊢
  have hs := (hg.add hz).const_mul (1/2:ℂ)
  change Tendsto _ _ (𝓝 ⟪G.form.embed v, (1/2:ℂ) • (x+G.form.T 1 x)⟫_ℂ)
  rw [inner_smul_right,inner_add_right]
  exact hs.congr' (hr.mono fun _ hn => (covariance_step _ _ _ hn).symm)

lemma translate_left (hv : v ∈ leftLocal d) : translate (-1) v ∈ leftLocal d := by
  obtain ⟨r,hr⟩ := left_interval (v:=v) hv
  exact HL_mono ((Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr
    (by push_cast; omega))) (Sh_mem_HL hr (-1))

/-- For each fixed test and degree there is a single finite radius
large enough for all terms in the binomial expansion. -/
theorem iterate_test (h : T.FixedEnds) (g : Estimate T β Q M L)
    (hc : ∀ w ∈ leftLocal d, Tested T G (Train.register d Q) x w)
    (j : ℕ) (hv : v ∈ leftLocal d) :
    ∀ᶠ r in atTop, Tested T G (iterateCut T β Q r j) (((Joint.meanShift G.equilibrium)^j) x) v := by
  induction j generalizing v with
  | zero =>
    rw [pow_zero]
    exact Eventually.of_forall fun _ => hc v hv
  | succ j ih =>
    obtain ⟨m,hm⟩ := physical_local R hv
    filter_upwards [eventually_ge_atTop m,ih hv,ih (translate_left hv)] with r hr h₁ h₂
    rw [iterate_step,pow_succ']
    exact advance_test h (g.bounds r j).1 (hm.mono fun _ hn => local_mono hr hn) h₁ h₂

end HalfLine

end Kpz.ThermalPressure

