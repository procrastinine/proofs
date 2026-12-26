import Kpz.ThermalCorrected.FieldState

/-!
# Local end terms preserving spin and field

Averaging the approximation over the field rotations preserves its
commutation with spin, since the two charges commute. The error and
the size of the support stay within the original bounds.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing




open Kpz.ThermalState.Block
namespace RegisterEnds

variable {d n e : ℕ} [NeZero d] {q : One d} {η ξ : Bond d} {field : Option (One d)}
  {β μ ν c : ℝ} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  {R : Registers Ω ι} {P : RegisterRows R d e c} {τ : ι → ℝ} {E : RegisterEnds P η n τ μ}
  {s : ∀ i, Mat (SymIdx 2 (R.size i))}

theorem Conserves.left_stationary (H : E.Conserves q s)
    (hstat : StaticChoice η q μ ξ β ν field)
    (hfield : ∀ ψ, field = some ψ → E.Conserves ψ (fun _ => 0))
    (hq : qᴴ = q) (hs : ∀ i, (s i)ᴴ = s i) {L : List ι} (hL : L.Nodup) (h : ℕ)
    (hD : P.load L ≤ 1) (hn : (h+2)*e ≤ n+1) (hτ : 0 ≤ (L.map τ).sum) :
    ∃ X, Xᴴ = X ∧ OnSites (between (n+1) 0 ((h+1)*e)) X ∧ ‖X‖ ≤ endSize μ ∧
      ‖X-E.incoming L‖ ≤ stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L ∧
      Commute X (auxHom Ω (Cfg d (n+1)) (listCharge R s L)+siteSum Ω d (n+1) q) ∧
      (∀ ψ, field = some ψ → Commute X (fieldMatrix η ψ Ω n)) := by
  obtain ⟨X,h₁,h₂,h₃,h₄,h₅⟩ := H.left_local hq hs hL h hD hn hτ
  cases hstat with
  | thermal => exact ⟨X,h₁,h₂,h₃,h₄,h₅,by simp⟩
  | @product ψ hp hc hq ν hb =>
    have hin : Commute (E.incoming L) (auxHom Ω (Cfg d (n+1)) 0+siteSum Ω d (n+1) ψ) := by
      have h₀ := (hfield ψ rfl).incoming hL (F:=0) fun _ _ _ => Commute.zero_right _
      have hz : listCharge R (fun _ => 0) L = 0 := by simp [listCharge]
      rwa [hz,add_zero] at h₀
    have hz : Commute (auxHom Ω (Cfg d (n+1)) 0+siteSum Ω d (n+1) ψ)
        (auxHom Ω (Cfg d (n+1)) (listCharge R s L)+siteSum Ω d (n+1) q) := by
      rw [map_zero,zero_add]
      refine Commute.add_right (aux_site_comm _ _).symm (Commute.map ?_ _)
      exact Commute.sum_left _ _ _ fun j _ => site_total hq j
    obtain ⟨Y,y₁,y₂,y₃,y₄,y₅,y₆⟩ := charge_local h₂ h₁ h₃ h₄ hp conjTranspose_zero hin h₅ hz
    rw [map_zero,zero_add] at y₅
    refine ⟨Y,y₂,y₁,y₃,y₄,y₆,?_⟩
    rintro _ ⟨⟩
    exact fieldMatrix_comm_of_total y₅ η

end RegisterEnds

end Kpz.ThermalCorrected
