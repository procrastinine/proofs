import Kpz.Ballistic.Product

/-!
# Variation of the train identity

Differentiate the finite intertwining equation before cancelling the
unitary. This avoids a derivative of its inverse. The two boundary
derivatives are the only surviving sources.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
variable {F : ℝ → Gate α d} {u : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M H K : ℝ → Matrix ι ι ℂ} {C E B : Matrix ι ι ℂ}

lemma slide_change (hu : (M u)ᴴ * M u = 1) (hs : ∀ᶠ x in 𝓝 u, SemiconjBy (M x) (H x) (K x))
    (hm : HasDerivAt M (-Complex.I • (M u * C)) u)
    (hh : HasDerivAt H E u) (hk : HasDerivAt K B u) :
    spinDeriv (H u) C = (M u)ᴴ * B * M u - E := by
  have hd := (hm.mul hh).unique
    ((hk.mul hm).congr_of_eventuallyEq (hs.mono fun _ hx => hx.eq))
  have e := congrArg (fun Z => (M u)ᴴ * Z) hd
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] at e
  simp only [← Matrix.mul_assoc (M u)ᴴ (M u),hu,Matrix.one_mul,
    ← Matrix.mul_assoc (K u) (M u),← hs.self_of_nhds.eq] at e
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (M u)ᴴ (M u),hu,Matrix.one_mul,neg_smul] at e
  rw [spinDeriv,smul_sub,Matrix.mul_assoc,sub_eq_sub_iff_add_eq_add]
  rw [show (M u)ᴴ * (B * M u) =
      -Complex.I • (C * H u) + E + Complex.I • (H u*C) by
        rw [neg_smul,e]; abel]
  rw [neg_smul]
  abel

end

namespace Regular
variable (h : Regular η F u)
include h

omit [Nonempty α] in
theorem change (n : ℕ) :
    spinDeriv (free η α n + thA (endSite false n) (coupling F false u))
      (passSum (F u) (coupling F false u) (n+1)) =
    (F u).Ugᴴ * thA (endSite true n) (deriv (coupling F true) u) * (F u).Ug -
      thA (endSite false n) (deriv (coupling F false) u) := by
  have ht (b : Bool) : HasDerivAt (fun t => free η α n + thA (endSite b n) (coupling F b t))
      (thA (endSite b n) (deriv (coupling F b) u)) u :=
    (term_derivative _ (h.differentiable b).hasDerivAt).const_add _
  exact slide_change (M:=fun t => (F t).Ug (r:=n+1)) (H:=fun t =>
    free η α n + thA (endSite false n) (coupling F false t))
    (K:=fun t => free η α n + thA (endSite true n) (coupling F true t))
    (F u).Ug_unitary.1 (h.slide.mono fun _ hx => hx n)
    (pass_derivative h.diff (n+1)) (ht false) (ht true)

theorem jet :
    ∃ J : Jet η (F u), J.C = (fun b => coupling F b u) ∧
      J.E = (fun b => deriv (coupling F b) u) := by
  obtain ⟨T,hT⟩ := h.exists_train
  refine ⟨⟨T,fun b => coupling F b u,fun b => deriv (coupling F b) u,
    coupling_herm h.diff,hT,?_⟩,rfl,rfl⟩
  intro n
  rw [hT]
  exact h.change n

omit [Nonempty α] in
lemma symmetry {J : Jet η (F u)} (hc : J.C = (fun b => coupling F b u))
    (hQ : Qᴴ = Q) (hq : Admissible η q)
    (hg : ∀ᶠ v in 𝓝 u, Commute (F v).R (localCharge Q q)) :
    J.Symmetry Q q := by
  refine ⟨hQ,hq,hg.self_of_nhds,fun b => ?_⟩
  rw [hc]
  exact coupling_commute h.diff hg b

end Regular

end Kpz.Ballistic
