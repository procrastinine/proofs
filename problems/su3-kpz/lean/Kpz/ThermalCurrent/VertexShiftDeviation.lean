import Kpz.ThermalCurrent.VertexShiftAverage
import Kpz.ThermalRegister.CutCompression
import Kpz.ThermalTransport.Compression

/-!
# Connected norm estimates for finite cut embeddings
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


def DevBound (U : Train η R) (β : ℝ) (A : CutSeries α d) (M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, deviation (U.centre n) β (A n) ≤ M+ε

def Approximates (U : Train η R) (G : GibbsLimit η β) (A : CutSeries α d)
    (x : G.form.H) (D : ℝ) : Prop :=
  ∀ v : Loc d, U.DevBound β (A - physicalLeft R v) (‖x - G.form.embed v‖ + D)

lemma NormBound.dev (h : U.NormBound β A M) : U.DevBound β A M :=
  fun ε hε => (h ε hε).mono fun n hn =>
    (deviation_le _ _ _ (U.centre_herm n)).trans hn

lemma DevBound.mono (h : U.DevBound β A M) (he : M ≤ D) : U.DevBound β A D :=
  fun ε hε => (h ε hε).mono fun _ hn => hn.trans (by linarith)

lemma DevBound.add (h : U.DevBound β A M) (g : U.DevBound β Y D) :
    U.DevBound β (A + Y) (M+D) := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),g (ε/2) (by positivity)] with n hn gn
  exact (deviation_sum _ _ _ _ (U.centre_herm n)).trans (by linarith)

lemma DevBound.smul (h : U.DevBound β A M) (z : ℂ) :
    U.DevBound β (z • A) (‖z‖*M) := by
  intro ε hε
  let δ := ε / (1+‖z‖)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (1+‖z‖) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h δ hd] with n hn
  have hs : centered (U.centre n) β (z • A n) = z • centered (U.centre n) β (A n) := by
    rw [ThermalState.centered,ThermalState.centered,gibbs_smul,smul_sub,smul_smul]
  rw [Pi.smul_apply,deviation_eq _ _ _ (U.centre_herm n),hs,map_smul,
    norm_smul,mul_div_assoc,← deviation_eq _ _ _ (U.centre_herm n)]
  exact (mul_le_mul_of_nonneg_left hn (norm_nonneg z)).trans (by linarith)

lemma DevBound.center (h : U.DevBound β A M) :
    U.NormBound β (fun n => centered (U.centre n) β (A n)) M := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  rwa [rms,thermalNorm,← centered_pair _ _ _ _ (U.centre_herm n)]

lemma centered_local (U : Train η R) (β : ℝ) (ha : LocalCut A) :
    LocalCut (fun n => centered (U.centre n) β (A n)) := by
  apply ha.sub
  obtain ⟨C,hC⟩ := ha.bound
  refine ⟨⟨0,Eventually.of_forall fun n b i _ =>
    (SU α i).comm_smul _ (SU α i).comm_one⟩,⟨C,?_⟩⟩
  filter_upwards [hC] with n hn
  rw [norm_smul,norm_one,mul_one]
  exact (norm_gibbs_le _ _ _ (U.centre_herm n)).trans hn

variable [Nonempty γ] {W : Train η S}

lemma DevBound.transfer (h : U.DevBound β A D)
    (f : ∀ n, Joint α d (edges n+1) →⋆ₐ[ℂ] Joint γ d (edges n+1))
    (hf : ∀ {X : CutSeries α d}, LocalCut X → U.NormBound β X D →
      W.NormBound β (fun n => f n (X n)) D)
    (ha : LocalCut A) : W.DevBound β (fun n => f n (A n)) D := by
  intro ε hε
  filter_upwards [(hf (U.centered_local β ha) h.center).dev ε hε] with n hn
  simpa only [ThermalState.centered,map_sub,map_smul,map_one,deviation_scalar β (W.centre_herm n)] using hn

lemma DevBound.right {Y' : CutSeries γ d} (h : W.DevBound β Y' D) (U : Train η R) (ha : LocalCut Y') :
    (U.combine W).DevBound β (fun n => includeRight R (n+2) (Y' n)) D :=
  h.transfer (fun n => includeRight R (n+2)) (fun hx hm => hm.right U hx) ha

lemma DevBound.left (h : U.DevBound β A D) (W : Train η S) (ha : LocalCut A) :
    (U.combine W).DevBound β (fun n => includeLeft S (n+2) (A n)) D :=
  h.transfer (fun n => includeLeft S (n+2)) (fun hx hm => hm.left W hx) ha

open Laurent

lemma DevBound.lift (h : U.DevBound β A D) (f : Emb α γ) (ha : LocalCut A) :
    (U.lift f).DevBound β (fun n => extendStar _ f (A n)) D :=
  h.transfer (fun _ => extendStar _ f) (fun _ hm => hm.lift f) ha

end Train
end Kpz.ThermalTransport
