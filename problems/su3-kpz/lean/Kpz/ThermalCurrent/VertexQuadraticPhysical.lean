import Kpz.ThermalCurrent.VertexQuadraticArrival
import Kpz.ThermalTransport.RegisterMean
import Kpz.ThermalCurrent.FreePair

/-!
# Static physical pairings for a reducible auxiliary space

The Hilbert-space limit is evaluated with a common register on both
sides. The centering term vanishes if the second observable is a
commutator direction. Neither auxiliary multiplicities nor degeneracy
of the physical cell enter this argument.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}


open Filter Topology Kpz.Rows.Finite
variable [Nonempty α] {D : ∀ n : ℕ, Joint α d n} {C : ℝ} {δ : ℕ → ℝ}

variable {G : GibbsLimit η β} {Q : Mat α} {q : One d} {C : G.PhysicalCut q}
  {O : Insertion d} {j : ℤ}

lemma Localized.observation_box {C' : ℝ} (h : Localized D C' δ) (S : Scale (Z η β))
    (hm : Forgets η β R ρ) {z : ℂ} (hz : Tendsto (mass η β D) atTop (𝓝 z))
    (hne : z ≠ 0) (hO : Endpoint.centered η β O) (ha : O.allows j) :
    Tendsto (fun t => observe η β D
      ((O.localOp R Q (t+1) (edges t+1))ᴴ * boxRegister R Q j t)) atTop
      (𝓝 (pairSeries η β (law η β S) R Q ρ O j)) := by
  have hl : Tendsto (fun t : ℕ => t+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  refine (h.observation (Q:=Q) S hm hz hne hl tendsto_id hO ha).congr'
    (Eventually.of_forall fun t => ?_)
  change observe η β D (jointTest R Q O (t+1) j (t+1+t+2)) = _
  rw [show t+1+t+2 = edges t+1 by unfold edges; omega,jointTest,Nat.cast_add,
    Nat.cast_one]
  rfl

theorem Ends.physical {U : Fin N → One d} (h : Ends η R T U L ε a E)
    (S : Scale (Z η β)) (hm : Forgets η β R ρ) (hO : centered η β O)
    (ha : O.allows j) :
    Tendsto (fun t => gibbs (Auxiliary.free η α (edges t) +
        thA (endSite false (edges t)) (E false)) β
      ((O.localOp R Q (t+1) (edges t+1))ᴴ * boxRegister R Q j t)) atTop
      (𝓝 (pairSeries η β (law η β S) R Q ρ O j)) := by
  obtain ⟨z,hz,hz'⟩ := h.mass_limit β
  refine ((h.localized β).observation_box (Q:=Q) S hm hz hz' hO ha).congr'
    (Eventually.of_forall fun t => ?_)
  rw [perturbed_observe]

private lemma physical_entry (hC : Realizes R Q C) (hf : Fresh η β R)
    (hp : 0 < G.susceptibility q)
    (hb : ∀ a, ∀ᶠ t in atTop, gibbs (Auxiliary.free η α (edges t)) β (boxRegister R Q a t) = 0)
    (S : Scale (Z η β)) (hd : Forgets η β R ρ)
    (hO : centered η β O) (ha : O.allows j) {v : ℕ → Loc d} {x : G.form.H}
    (hX : LocalApproximation η β (fun t => O.localOp R Q (t+1) (edges t+1)) v)
    (hx : Tendsto (fun k => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
      G.form.embed (v k)) atTop (𝓝 x)) :
    (G.susceptibility q:ℂ) * ⟪x,G.form.T j C.b⟫_ℂ =
      pairSeries η β (law η β S) R Q ρ O j := by
  have hy : Tendsto (fun k => G.form.embed (translate j (finiteRegister R Q k))) atTop
      (𝓝 ((Real.sqrt (G.susceptibility q):ℂ) • G.form.T j C.b)) := by
    simpa only [Function.comp_def,map_smul,InvariantForm.T_embed] using
      ((G.form.T j).continuous.tendsto _).comp (unscale_charge hp hC.spin)
  have ht := free_pair hX (translated_register Q hf j) (unscale_charge hp hx) hy
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    Real.mul_self_sqrt hp.le] at ht
  have hz : Tendsto (mass η β (unperturbed α d)) atTop (𝓝 1) := by
    rw [show mass η β (unperturbed α d) = fun _ => 1 from funext (free_mass η β)]
    exact tendsto_const_nhds
  refine tendsto_nhds_unique (ht.congr' ?_)
    (free_localized.observation_box (Q:=Q) S hd hz one_ne_zero hO ha)
  filter_upwards [hb j] with t h
  rw [free_observe,covariance,ThermalState.connected,h,mul_zero,sub_zero,Auxiliary.free,gibbs_joint,
    Block.freeState_eval]

theorem physical_pair (hC : Realizes R Q C) (hf : Fresh η β R)
    (hp : 0 < G.susceptibility q) (hc : CurrentSymmetry η q R)
    (hb : ∀ a, ∀ᶠ t in atTop, gibbs (Auxiliary.free η α (edges t)) β (boxRegister R Q a t) = 0)
    (S : Scale (Z η β)) (hd : Forgets η β R ρ) :
    (∀ j : ℤ, 0 ≤ j → (G.susceptibility q:ℂ) * ⟪C.b,G.form.T j C.b⟫_ℂ =
      pairSeries η β (law η β S) R Q ρ .spin j) ∧
    (∀ j : ℤ, (G.susceptibility q:ℂ) * ⟪G.normalizedCurrent q,G.form.T j C.b⟫_ℂ =
      pairSeries η β (law η β S) R Q ρ (.current (η.jcur2 q)) j) := by
  constructor
  · intro j hj
    exact physical_entry hC hf hp hb S hd (O:=.spin) trivial hj (hf.register Q) hC.spin
  intro j
  refine physical_entry hC hf hp hb S hd (O:=.current (η.jcur2 q))
    (hc.mark_zero β) trivial (v:=fun _ => spinCurrent η q) ?_ tendsto_const_nhds
  have he : (fun t => (Insertion.current (η.jcur2 q)).localOp R Q (t+1) (edges t+1)) =
      fun t => siteBox α t (spinCurrent η q) := by
    funext t
    have ht : inBox t 0 (spinCurrent η q) = padL d 0 (edges t+1) (t+1) 2 (η.jcur2 q) := by
      rw [← Bond.padL_shift 0 (-(t+1:ℤ)),padL_apply]
      change toMat (0-(t+1:ℤ)) (edges t+1) (emb 0 2 (η.jcur2 q)) = _
      rw [show 0 + -(t+1:ℤ) + ((t+1:ℕ):ℤ) = 0 by omega,sub_eq_add_neg]
    rw [siteBox,ht]
    rfl
  rw [he]
  exact local_fixed α (spinCurrent η q)

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
