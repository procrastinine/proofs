import Kpz.ThermalCorrected.FieldWord
import Kpz.ThermalCorrected.CurrentAverage

/-!
# Comparing the norms before and after completing the field

In a product state the Gibbs operator for the bond sum lacks one
one-site term. A bound on changes at the ends compares its thermal
norm to the one for the full field, uniformly in the chain length
and the dimension of the auxiliary space.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing




variable {d n v : ℕ} [NeZero d] {q ψ : One d} {η ξ : Bond d} {field : Option (One d)}
    {β μ ν δ : ℝ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

def terminalTerm (field : Option (One d)) (W : Joint α d (n+1)) :=
  match field with
  | none => W
  | some ψ => siteHom α _ (loc (Fin.last n) (-ψ))

omit [Nonempty α] in
theorem terminal_field (hv : 1 ≤ v) (ψ : One d) :
    let X : Joint α d (n+1) := siteHom α _ (loc (Fin.last n) (-ψ))
    OnSites (endsSites n v) X ∧ ‖X‖ ≤ ‖ψ‖ := by
  intro X
  refine ⟨?_,(norm_siteHom _ _).trans ((Kpz.Experiment.norm_loc_op_le _ _).trans_eq (norm_neg ψ))⟩
  intro y hy
  apply Kpz.Rows.Gate.SU_comm_siteHom
  exact comm_loc_of_ne (by
    intro h
    subst y
    exact hy (Finset.mem_union_right _ (mem_between.mpr (by simp only [Fin.val_last]; omega)))) _

omit [NeZero d] [Nonempty α] in
theorem initial_near {X X₀ : Joint α d (n+1)} (field : Option (One d))
    (hh : Xᴴ = X) (hX : ‖X-X₀‖ ≤ δ) :
    (initialTerm field X)ᴴ = initialTerm field X ∧ ‖initialTerm field X-initialTerm field X₀‖ ≤ δ := by
  cases field
  · exact ⟨hh,hX⟩
  · exact ⟨conjTranspose_zero,by simpa [initialTerm] using (norm_nonneg _).trans hX⟩

omit [Nonempty α] in
theorem StaticChoice.terminal (h : StaticChoice η q μ ξ β ν field)
    (hv : 1 ≤ v) {W : Joint α d (n+1)}
    (hW : OnSites (endsSites n v) W) (hB : ‖W‖ ≤ 2*RegisterEnds.endSize μ) :
    OnSites (endsSites n v) (terminalTerm field W) ∧
      ‖terminalTerm field W‖ ≤ 2*RegisterEnds.endSize ν := by
  cases h with
  | thermal => exact ⟨hW,hB⟩
  | @product ψ hp hc hs ν hb =>
    have h₁ := terminal_field (α:=α) (n:=n) hv ψ
    exact ⟨h₁.1,h₁.2.trans (by unfold RegisterEnds.endSize; linarith [norm_nonneg ψ])⟩

theorem StaticChoice.average (h : StaticChoice η q μ ξ β ν field)
    (W : Joint α d (edges n+1)) (i : ℕ → Fin (edges n)) (k : ℝ) (N : ℕ) :
    imagAverage (free η α (edges n) + W) (physicalBeta field β)
        (plane k N (indexOp α (density η q) i)) =
      imagAverage (cutEnergy ξ α (terminalTerm field W)) β
        (plane k N (indexOp α (density η q) i)) := by
  cases h with
  | thermal => rw [RegisterEnds.free_energy]; rfl
  | product hp hc hs hb =>
    simp only [physicalBeta,Option.isSome_some,ite_true,imagAverage_zero,terminalTerm,
      field_full _ η,field_average hc hs]

def Compares (η ξ : Bond d) (β : ℝ) (field : Option (One d)) (C : ℝ) : Prop :=
  ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (X Z : Joint α d (n+1)), thermalNorm (equilibrium η field X) β Z ≤
      C * thermalNorm (siteHom α _ (bondEnergy ξ univ) + initialTerm field X) β Z

theorem StaticChoice.compare (h : StaticChoice η q μ ξ β ν field) :
    ∃ C, 1 ≤ C ∧ Compares η ξ β field C := by
  cases h with
  | thermal =>
    refine ⟨1,le_rfl,fun {n α} _ _ _ X Z => ?_⟩
    rw [one_mul]
    simp only [equilibrium,RegisterEnds.free_energy,initialTerm,Option.isSome_none,
      Bool.false_eq_true,ite_false,le_refl]
  | @product ψ hp hc hs ν hb =>
    let ξ := fieldBond (show (-ψ)ᴴ = -ψ by rw [conjTranspose_neg,hp])
    obtain ⟨C,hC,h⟩ := ends_change ξ 1 ‖ψ‖ 1
    refine ⟨C,hC,fun {n α} _ _ _ X Z => ?_⟩
    have h₁ := terminal_field (α:=α) (n:=n) le_rfl ψ
    have h₂ := h h₁.1 OnSites.zero h₁.2 (by rw [norm_zero]; exact norm_nonneg _)
      (by rw [conjTranspose_siteHom,conjTranspose_loc,conjTranspose_neg,hp]) conjTranspose_zero Z
    change thermalNorm (cutEnergy ξ α _) _ _ ≤ _ at h₂
    dsimp only [ξ] at h₂
    rw [field_full _ η] at h₂
    exact h₂

theorem StaticChoice.view (h : StaticChoice η q μ ξ β ν field)
    {N r : ℕ} {B k : ℝ} {X : Joint α d (edges n+1)} {i : ℕ → Fin (edges n)}
    (hv : View η q B r N k (free η α (edges n)+X) (plane k N (indexOp α (density η q) i)))
    (hx : InBall (endSite false (edges n)) (2*v) X) (hh : Xᴴ = X) (hB : ‖X‖ ≤ B)
    (hi : CentralBlock i N (r+v)) (hX : ∀ ψ, field = some ψ → Commute X (fieldMatrix η ψ α (edges n))) :
    StateView η q B r N k (free η α (edges n)+X) (equilibrium η field X)
      (plane k N (indexOp α (density η q) i)) field := by
  cases h with
  | thermal => exact hv.thermal
  | product hp hc hs hb => exact StateView.product hp hc hv hx hh hB hi (hX _ rfl)

end Kpz.ThermalCorrected
