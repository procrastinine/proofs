import Kpz.ThermalDefect.CutFactors

/-!
# The other register via the finite interchange

The comparison takes place in the product norm before either
boundary is sent to infinity. Only a one-row estimate is needed.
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
open Kpz.Yangian.Mixed Kpz.Profile.Cut

namespace Auxiliary

variable {n : ℕ}

variable {M : PairM α γ}

lemma head_interchange (h : Swaps M R.R S.R) (k : ℕ) :
    auxHom (α × γ) (Cfg d n) M * (joinGate R S).Uk k =
      (R.stack S).Uk k * auxHom _ _ M := by
  rw [join_head,head_stack,eA2_left,eB2_right,Gate.Uk_eq_Ul,Gate.Uk_eq_Ul]
  exact h.sweep _ (lk_nodup _)

omit [NeZero d] [Nonempty α] [DecidableEq α] in
lemma pull_register {X Y U : Matrix α α ℂ} (h : U * X = Y * U) (Q : Matrix α α ℂ) :
    Xᴴ * turnBy Uᴴ Q * X = turnBy Uᴴ (Yᴴ * Q * Y) := by
  calc
    _ = (U * X)ᴴ * Q * (U * X) := by
      simp only [turnBy,conjTranspose_conjTranspose,conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [h]
      simp only [turnBy,conjTranspose_conjTranspose,conjTranspose_mul,Matrix.mul_assoc]

theorem pulled_spin (h : Swaps M R.R S.R) (Q : Matrix α α ℂ) (n : ℕ) :
    fullRegister (joinGate R S) (turnBy Mᴴ (auxHom α γ Q)) n =
      turnBy (auxHom (α × γ) _ Mᴴ) (eA2 γ (fullRegister R Q n)) := by
  rw [← stack_spin,fullRegister,← conjugate_spin,← conjTranspose_auxHom,
    pull_register (head_interchange h _)]
  rfl

end Auxiliary

namespace Train
variable {M : PairM α γ}

lemma register_left (T : Train η (joinGate R S)) (h : Swaps M R.R S.R)
    (hu : Mᴴ * M = 1) {Q : Matrix α α ℂ} (hf : Fresh η β R)
    {x : G.form.H}
    (hx : Tendsto (fun m => G.form.embed (finiteRegister R Q m)) atTop (𝓝 x)) :
    T.Approximates G (register d (turnBy Mᴴ (auxHom α γ Q))) x 0 := by
  have hm : Mᴴᴴ * Mᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm]; exact hu
  have hv := ((hf.register Q).eA γ).turn hm
  have he := funext (pulled_spin h Q)
  apply T.register_approximates _ hx
  rw [he]
  exact hv

lemma register_right (T : Train η (joinGate R S)) {Q : Matrix γ γ ℂ}
    (hf : Fresh η β S) {x : G.form.H}
    (hx : Tendsto (fun m => G.form.embed (finiteRegister S Q m)) atTop (𝓝 x)) :
    T.Approximates G (register d (siteHom α γ Q)) x 0 := by
  have hv := (hf.register Q).eB α
  have he := funext (join_spin R S Q)
  apply T.register_approximates _ hx
  rw [he]
  exact hv

end Train
end Kpz.ThermalTransport
