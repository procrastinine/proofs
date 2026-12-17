import Kpz.ThermalDefect.CutRegister

/-!
# Changing the register of a finite sweep

A trace-preserving embedding on the auxiliary space leaves the
local approximation error unchanged, even when the register has
already interacted with a long stretch of sites.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
    {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty γ] {R : Gate α d} {S : Gate γ d}

open Laurent
open Kpz.Yangian.Mixed

namespace Auxiliary

variable {n : ℕ}

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma conjugate_spin (U : Matrix α α ℂ) (Q : Matrix α α ℂ) :
    turnBy (auxHom α γ U) (auxHom α γ Q) = auxHom α γ (turnBy U Q) := by
  rw [turnBy,turnBy,map_mul,map_mul,conjTranspose_auxHom]

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma conjugate_site {U : Matrix α α ℂ} (hu : Uᴴ * U = 1) (X : Matrix γ γ ℂ) :
    turnBy (auxHom α γ U) (siteHom α γ X) = siteHom α γ X := by
  rw [turnBy,aux_site_comm,Matrix.mul_assoc,conjTranspose_auxHom,
    ← map_mul,mul_eq_one_comm.mp hu,map_one,Matrix.mul_one]

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma unit_slot {U : Matrix α α ℂ} (hu : Uᴴ * U = 1) :
    (auxHom α γ U)ᴴ * auxHom α γ U = 1 := by
  rw [conjTranspose_auxHom,← map_mul,hu,map_one]

end Auxiliary

variable {Z : CutSeries α d} {v : ℕ → Loc d}

theorem LocalApproximation.embed (h : LocalApproximation η β Z v)
    (f : ∀ n, Joint α d (edges n+1) →⋆ₐ[ℂ] Joint γ d (edges n+1))
    (hf : ∀ n X, f n (siteHom α _ X) = siteHom γ _ X) :
    LocalApproximation η β (fun n => f n (Z n)) v := by
  intro ε hε
  filter_upwards [h ε hε] with m hm
  filter_upwards [hm] with n hn
  dsimp only [siteBox,free] at hn ⊢
  rw [← hf,← hf,← map_sub,← star_adj,← map_mul]
  exact (congrArg Complex.re (gibbs_hom (f n).toAlgHom _ _ _)).le.trans hn

theorem LocalApproximation.turn (h : LocalApproximation η β Z v)
    {U : Matrix α α ℂ} (hu : Uᴴ * U = 1) :
    LocalApproximation η β (fun n => turnBy (auxHom α _ U) (Z n)) v :=
  h.embed (fun _ => turnHom _ (unit_slot hu)) (fun _ X => conjugate_site hu X)

theorem LocalApproximation.eA (h : LocalApproximation η β Z v)
    (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ] :
    LocalApproximation η β (fun n => eA2 γ (Z n)) v :=
  h.embed (fun _ => { eA2 γ with map_star' := fun _ => eA2_conjTranspose _ })
    (fun _ X => eA2_site X)

theorem LocalApproximation.eB (h : LocalApproximation η β Z v)
    (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ] :
    LocalApproximation η β (fun n => eB2 γ (Z n)) v :=
  h.embed (fun _ => { eB2 γ with map_star' := fun _ => eB2_conjTranspose _ })
    (fun _ X => eB2_site X)

end Kpz.ThermalTransport
