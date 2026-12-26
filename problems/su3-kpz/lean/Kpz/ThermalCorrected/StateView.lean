import Kpz.ThermalCorrected.PlaneView
import Kpz.ThermalRegister.CutBall

/-!
# Current measurements with a separate Gibbs operator

There are two choices of equilibrium weights. In a thermal state
they are computed from the Hamiltonian with its boundary term.
At zero inverse temperature in a fixed field the weights come
from the field on the physical sites, while the Hamiltonian still
determines the time evolution.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p q : One d} {k : ℝ} {H D W : M ι}

def fieldMatrix (η : Bond d) (p : One d) (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :=
  siteHom α (Cfg d (n+1)) (fieldEnergy η 0 p n)

theorem fieldMatrix_herm (η : Bond d) (hp : pᴴ = p) (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    (fieldMatrix η p α n)ᴴ = fieldMatrix η p α n := by
  rw [fieldMatrix,conjTranspose_siteHom,fieldEnergy_herm η 0 hp]

omit [Nonempty α] in
theorem fieldMatrix_comm (hc : η.Conserves p) {X : Joint α d (n+1)}
    (hx : Commute X (fieldMatrix η p α n)) :
    Commute (free η α n + X) (fieldMatrix η p α n) :=
  Commute.add_left ((fieldEnergy_commute η 0 hc n).symm.map (siteHom α _)) hx

/-- A current measurement with all the physical sites included in the field. -/
def FieldView (η : Bond d) (q p : One d) (B : ℝ) (r N : ℕ) (k : ℝ) (H D W : M ι) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (n w : ℕ) (b : Bool) (X : Joint α d (edges n+1)) (i : ℕ → Fin (edges n))
    (f : Joint α d (edges n+1) →⋆ₐ[ℂ] M ι),
    InBall (endSite b (edges n)) (2*w) X ∧ Xᴴ = X ∧ ‖X‖ ≤ B ∧
    CentralBlock i N (r+w) ∧ Commute (free η α (edges n)+X) (fieldMatrix η p α (edges n)) ∧
    H = f (free η α (edges n)+X) ∧ D = f (fieldMatrix η p α (edges n)) ∧
    W = f (plane k N (indexOp α (density η q) i))

/-- A current wave and the stationary state in which it is measured. -/
structure StateView (η : Bond d) (q : One d) (B : ℝ) (r N : ℕ) (k : ℝ)
    (H D W : M ι) (field : Option (One d)) : Prop where
  physical : View η q B r N k H W
  herm : Dᴴ = D
  stationary : Commute H D
  weights : match field with
    | none => D = H
    | some p => FieldView η q p B r N k H D W

omit [Nonempty ι] in
lemma View.thermal (h : View η q B r N k H W) : StateView η q B r N k H H W none :=
  ⟨h,h.herm,Commute.refl _,rfl⟩

theorem StateView.product {X : Joint α d (edges n+1)} {i : ℕ → Fin (edges n)}
    {b : Bool} {w : ℕ} (hp : pᴴ = p) (hc : η.Conserves p)
    (hv : View η q B r N k (free η α (edges n)+X) (plane k N (indexOp α (density η q) i)))
    (hx : InBall (endSite b (edges n)) (2*w) X) (hh : Xᴴ = X) (hB : ‖X‖ ≤ B)
    (hi : CentralBlock i N (r+w)) (hX : Commute X (fieldMatrix η p α (edges n))) :
    StateView η q B r N k (free η α (edges n)+X) (fieldMatrix η p α (edges n))
      (plane k N (indexOp α (density η q) i)) (some p) := by
  have h := fieldMatrix_comm hc hX
  refine ⟨hv,fieldMatrix_herm η hp _ _,h,?_⟩
  exact ⟨α,inferInstance,inferInstance,inferInstance,n,w,b,X,i,StarAlgHom.id ℂ _,hx,hh,hB,
    hi,h,rfl,rfl,rfl⟩

/-- The finite current test at times up to a fixed fraction of the
distance from the ends. -/
def Tracks (η : Bond d) (q : One d) (β : ℝ) (field : Option (One d))
    (Z : Spectrum) (χ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ S C : ℝ, 1 ≤ S ∧ 0 < C ∧ ∀ a : ℕ, 4 ≤ a → ∀ᶠ r : ℕ in atTop,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {k T : ℝ} {H D W : M ι}, StateView η q B r (r^a) k H D W field → 0 < T → S*T ≤ r →
      Signal (Z.I k) T C (↑(r^a)*χ) β H D W

theorem tracks_thermal (G : GibbsLimit η β) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q) :
    Tracks η q β none (G.charge q hc hp).spectrum.symm (G.susceptibility q) := by
  intro B
  obtain ⟨S,D,hs,hd,h⟩ := view_signal G hc hp hq B
  refine ⟨S,D,hs,hd,fun a ha => ?_⟩
  filter_upwards [h a ha] with r hr
  intro ι _ _ _ k T H K W hv ht htr
  have e : K = H := hv.weights
  rw [e]
  exact hr hv.physical ht htr

end Kpz.ThermalTransport.FiniteRow
