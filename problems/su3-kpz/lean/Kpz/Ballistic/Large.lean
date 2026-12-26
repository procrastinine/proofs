import Kpz.Ballistic.Test
import Kpz.Ballistic.Stability

/-!
# Sending the coupling to zero

When the incoming coupling vanishes, the limiting end state becomes
a product. Uniform convergence of the finite-volume derivatives gives
the same decoupling for the response, even if the observable has to
be rescaled to get a nonzero limit.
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
open Kpz.ThermalHierarchy

omit [Nonempty α] in
lemma detached (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (hp : ψᴴ = ψ) (n : ℕ) :
    Boundary.exponent (fieldAt η β hp false) (attachment β P ψ 0) n =
      (β:ℂ) • free η α n - fullCharge P ψ (n+1) := by
  rw [attached_eq,endWeight,fieldEnergy,← Complex.coe_smul,map_sub,map_smul,
    smul_zero,map_sub,map_zero,thA_aux,Auxiliary.free,fullCharge,chargeOn]
  abel

omit [Nonempty α] in
lemma detached_conserved (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q)
    (hc : Commute ψ q) (hp : Admissible η ψ) (hq : Admissible η q) (β : ℝ) :
    Boundary.Conserved (fieldAt η β hp.herm false) (attachment β P ψ 0) Q q := by
  refine ⟨?_,hQ,hq.herm,fun n => ?_⟩
  · rw [attachment,adjusted,smul_zero,zero_sub,conjTranspose_sub,conjTranspose_neg,
      conjTranspose_auxHom,conjTranspose_siteHom,hP,hp.herm]
  · rw [detached]
    exact ((energy_charge hq.conserved Q n).smul_left _).sub_left (charge_charge hpq hc _)

lemma Regular.conserved (h : Regular η F u)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hp : Admissible η ψ) (hq : Admissible η q)
    (hF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in 𝓝 u, Commute (F t).R (localCharge Q q)) (β : ℝ) :
    Boundary.Conserved (fieldAt η β hp.herm false)
      (attachment β P ψ (coupling F false u)) Q q := by
  obtain ⟨J,hC,-⟩ := h.jet
  have hh := J.compatible (h.symmetry hC hP hp hF) (h.symmetry hC hQ hq hQF) hpq hc β
  rwa [hC] at hh

lemma nearby {p : ℝ → Prop} (h : ∀ᶠ t in atTop, p t) :
    ∀ᶠ u in atTop, ∀ᶠ t in 𝓝 u, p t := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop b] with u hu
  filter_upwards [lt_mem_nhds hu] with v hv
  exact hb v (le_of_lt hv)

theorem large {z : ℝ → ℂ}
    (h : ∀ᶠ u in atTop, Regular η F u)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hp : Admissible η ψ) (hq : Admissible η q)
    (hF : ∀ᶠ t in atTop, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in atTop, Commute (F t).R (localCharge Q q))
    (h₀ : Tendsto (coupling F false) atTop (𝓝 0))
    (he : Tendsto (fun u => z u • deriv (coupling F false) u) atTop (𝓝 E))
    (β : ℝ) :
    Tendsto (fun u => z u * deriv (endTest η β P ψ Q q F u) 0) atTop
      (𝓝 (deriv (endMean η β P ψ 0 E Q q) 0)) := by
  have ht : Tendsto (fun u => attachment β P ψ (coupling F false u)) atTop
      (𝓝 (attachment β P ψ 0)) :=
    ((h₀.const_smul _).sub_const _).sub_const _
  have hd := detached_conserved hP hQ hpq hc hp hq β
  have hh : ∀ᶠ u in atTop, Boundary.Conserved (fieldAt η β hp.herm false)
      (attachment β P ψ (coupling F false u)) Q q := by
    filter_upwards [h,nearby hF,nearby hQF] with u hu hf hf'
    exact hu.conserved hP hQ hpq hc hp hq hf hf' β
  rw [endMean_eq η β P hp.herm,(hd.hasDerivAt E).deriv]
  refine (Boundary.stable hd hh ht he).congr' ?_
  filter_upwards [hh] with u hu
  rw [endTest,endMean_eq η β P hp.herm,(hu.hasDerivAt _).deriv,hu.scale]

theorem large_ballistic {z : ℝ → ℂ}
    (h : ∀ᶠ u in atTop, Regular η F u)
    (hs : ∀ᶠ u in atTop, Simple (F u))
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hpq : Commute P Q) (hc : Commute ψ q)
    (hq : Admissible η q) (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (hF : ∀ᶠ t in atTop, Commute (F t).R (localCharge P ψ))
    (hQF : ∀ᶠ t in atTop, Commute (F t).R (localCharge Q q))
    (h₀ : Tendsto (coupling F false) atTop (𝓝 0))
    (he : Tendsto (fun u => z u • deriv (coupling F false) u) atTop (𝓝 E))
    (hne : deriv (endMean η β P ψ 0 E Q q) 0 ≠ 0) :
    0 < ((G.charge q hq.conserved hχ).spectrum.symm.I 0).real {0} := by
  have hl := large h hP hQ hpq hc ⟨G.real,G.conserved⟩ hq hF hQF h₀ he β
  obtain ⟨u,hu,hs',hf,hf',hn⟩ := (h.and (hs.and ((nearby hF).and
    ((nearby hQF).and (hl.eventually_ne hne))))).exists
  exact hu.ballistic hs' hP hQ hpq hc hq G hχ hf hf' (right_ne_zero_of_mul hn)


end Kpz.Ballistic
