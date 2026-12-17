import Kpz.ThermalDefect.CutPairing
import Kpz.ThermalCurrent.LaxCut
import Kpz.ThermalRegister.CutProduct

/-!
# Recovering a physical cut from a register observable

The auxiliary spin at the cut represents the transported spin
before division by the square root of the susceptibility.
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

def register (d : ℕ) (Q : Matrix α α ℂ) : CutSeries α d :=
  fun n => auxHom α (Cfg d (edges n+1)) Q

omit [Nonempty α] [NeZero d] in
lemma register_local (Q : Matrix α α ℂ) : LocalCut (register d Q) := by
  refine ⟨⟨0,Eventually.of_forall fun n => Middle.aux n 0 Q⟩,
    ⟨‖Q‖,Eventually.of_forall fun n => ?_⟩⟩
  let f : Matrix α α ℂ →⋆ₐ[ℂ] Joint α d (edges n+1) :=
    { auxHom α _ with map_star' := fun X => (conjTranspose_auxHom X).symm }
  exact NonUnitalStarAlgHom.norm_apply_le f Q

omit [Nonempty α] in
lemma register_deviation (T : Train η R) (β : ℝ) (Q : Matrix α α ℂ)
    (v : Loc d) (n : ℕ) :
    deviation (T.centre n) β (register d Q n - physicalLeft R v n) =
      deviation (T.energy false n) β (fullRegister R Q n - siteBox α n v) := by
  have he : turnBy (R.Uk (r:=edges n+1) (n+2))ᴴ
      (register d Q n - physicalLeft R v n) = fullRegister R Q n - siteBox α n v := by
    rw [physicalLeft,show ∀ U X Y : Joint α d (edges n+1),
      turnBy U (X-Y) = turnBy U X - turnBy U Y from fun U X Y => by
      simp only [turnBy,Matrix.mul_sub,Matrix.sub_mul],
      turnBy_remove (R.Uk_unitary _).1,register,turnBy,conjTranspose_conjTranspose]
    rfl
  rw [deviation,centre,turn_covariance (head_unit R (n+2)),T.cut_incoming,he]
  rfl

lemma register_approximates (T : Train η R) {Q : Matrix α α ℂ}
    {v : ℕ → Loc d} (h : LocalApproximation η β (fullRegister R Q) v)
    (hx : Tendsto (fun m => G.form.embed (v m)) atTop (𝓝 x)) :
    T.Approximates G (register d Q) x 0 := by
  apply Approximates.of_dense
  intro ε hε
  obtain ⟨m,hm,hv⟩ := ((h.deviation_bound T ε hε).and
    (Metric.tendsto_nhds.mp hx ε hε)).exists
  rw [dist_comm,dist_eq_norm] at hv
  refine ⟨_,hv.le,?_⟩
  intro δ hδ
  filter_upwards [hm] with n hn
  rw [Pi.sub_apply,T.register_deviation]
  exact hn.trans (by linarith)

end Train

namespace GibbsLimit.PhysicalCut

variable {q : One d} {C : G.PhysicalCut q}

def transported (C : G.PhysicalCut q) : G.form.H :=
  ((Real.sqrt (G.susceptibility q) : ℝ) : ℂ) • C.b

omit [Nonempty α] in
theorem limit_transported {Q : Matrix α α ℂ}
    (hp : 0 < G.susceptibility q) (hc : Realizes R Q C) :
    Tendsto (fun m => G.form.embed (finiteRegister R Q m)) atTop (𝓝 C.transported) := by
  have ht := tendsto_const_nhds (f:=atTop (α:=ℕ))
    (x:=((Real.sqrt (G.susceptibility q) : ℝ) : ℂ))
  refine (ht.smul hc.spin).congr' (Eventually.of_forall fun n => ?_)
  simp only [smul_smul,Complex.ofReal_inv,mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'),one_smul]

theorem at_cut (T : Train η R) (h : Fresh η β R) {Q : Matrix α α ℂ}
    (hp : 0 < G.susceptibility q) (hc : Realizes R Q C) :
    T.Approximates G (Train.register d Q) C.transported 0 :=
  T.register_approximates (h.register Q) (limit_transported hp hc)

end GibbsLimit.PhysicalCut
end Kpz.ThermalTransport
