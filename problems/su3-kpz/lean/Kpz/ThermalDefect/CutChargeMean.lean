import Kpz.ThermalDefect.CutCenter

/-!
# The register spin has zero mean at the cut

It suffices that the spin of one of the two rows is a sum of
commutators for the conserved rotations. The end terms of the
combined row need no separate symmetry assumption.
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

namespace Train

variable {T : Train η R} {W : Train η S} {A B : CutSeries α d} {x y : G.form.H}

variable {N : ℕ}

omit [Nonempty α] in
lemma register_value (T : Train η R) (β : ℝ) (Q : Matrix α α ℂ) (n : ℕ) :
    gibbs (T.centre n) β (register d Q n) =
      gibbs (T.energy false n) β (fullRegister R Q n) := by
  rw [centre,turnBy_gibbs (head_unit R (n+2)) β (T.cut _ _),T.cut_incoming,
    register,turnBy,conjTranspose_conjTranspose]
  rfl

lemma register_mean_of_free (T : Train η R) {Q : Matrix α α ℂ} {v : ℕ → Loc d}
    (h : LocalApproximation η β (fullRegister R Q) v)
    (hz : ∀ᶠ n in atTop, gibbs (free η α (edges n)) β (fullRegister R Q n) = 0) :
    Tendsto (fun n => gibbs (T.centre n) β (register d Q n)) atTop (𝓝 0) := by
  refine (h.mean T).congr' ?_
  filter_upwards [hz] with n hn
  rw [hn,sub_zero,register_value]

lemma free_charge_zero {Q : Matrix α α ℂ} {V : Fin N → One d} {L : Fin N → Matrix α α ℂ}
    (hs : ConservedRotations η R V L) (hq : CommutatorDirection L Q) (β : ℝ) :
    ∀ᶠ n in atTop, gibbs (free η α (edges n)) β (fullRegister R Q n) = 0 := by
  filter_upwards [hs.box_zero hq β 0] with n hn
  have hi : (((n:ℤ)+1+1+0).toNat) = n+2 := by omega
  simpa only [boxRegister,hi,prefixRegister,fullRegister] using hn

theorem register_mean (T : Train η R) {Q : Matrix α α ℂ} (hf : Fresh η β R)
    {V : Fin N → One d} {L : Fin N → Matrix α α ℂ}
    (hs : ConservedRotations η R V L) (hq : CommutatorDirection L Q) :
    Tendsto (fun n => gibbs (T.centre n) β (register d Q n)) atTop (𝓝 0) :=
  T.register_mean_of_free (hf.register Q) (free_charge_zero hs hq β)

theorem inner_register_mean (T : Train η (joinGate R S)) {Q : Matrix γ γ ℂ}
    (hf : Fresh η β S) {V : Fin N → One d} {L : Fin N → Matrix γ γ ℂ}
    (hs : ConservedRotations η S V L) (hq : CommutatorDirection L Q) :
    Tendsto (fun n => gibbs (T.centre n) β (register d (siteHom α γ Q) n))
      atTop (𝓝 0) := by
  apply T.register_mean_of_free (v:=finiteRegister S Q)
  · rw [funext (join_spin R S Q)]
    exact (hf.register Q).eB α
  filter_upwards [free_charge_zero hs hq β] with n hn
  rw [join_spin,← hn]
  have ht := gibbs_hom (eB2 α) (free η γ (edges n)) (fullRegister S Q n) β
  rw [free,eB2_site] at ht
  exact ht

end Train
end Kpz.ThermalTransport
