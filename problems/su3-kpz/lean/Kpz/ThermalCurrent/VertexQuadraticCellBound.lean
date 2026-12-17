import Kpz.ThermalCurrent.VertexQuadraticJetWalk
import Kpz.ThermalCurrent.VertexQuadraticCell

/-!
# Endpoint perturbations for blocked quadratic rows

For a fixed cell, the number of factors used to propagate a spectral
derivative is bounded. All the dependence on rapidity therefore
remains in the estimate for the source at the crossing.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic




open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}



open Kpz.ThermalRegister.Response Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a b : ℝ} {m n : ℕ}


variable [NeZero d] [NeZero m] [Nonempty α] {Q : RationalSquare V}
  {R : Gate α d} {K : ℝ → PairM α (Fin d)}

omit [NeZero m] [Nonempty α] [NeZero d] in
lemma smooth_encode {X : Joint α d m} (hx : Smooth (lift L (Cfg d m)) ε X a) :
    Smooth (lift L (Fin (d^m))) ε (encodeRegister α d m X) a := by
  let F : PairM α (Cfg d m) →⋆ₐ[ℂ] PairM α (Fin (d ^ m)) :=
    { encodeRegister α d m with map_star' := fun X => encodeRegister_star X }
  have he := smooth_map (encodeRegister α d m)
    (fun Y => NonUnitalStarAlgHom.norm_apply_le F Y) hx
  have hl : (fun i => encodeRegister α d m (lift L (Cfg d m) i)) = lift L (Fin (d^m)) := by
    funext i
    rw [lift,lift,encodeRegister,extend_aux]
  rwa [hl] at he

omit [NeZero m] in
lemma smooth_cell (m : ℕ) (he : 0 ≤ ε)
    (hr : Smooth (lift L (Fin d)) ε R.R a) :
    Smooth (lift L (Fin (d^m))) ε (cellGate R m).R ((4*a)^m) := by
  apply smooth_encode
  have hlist (l : List (Fin m)) :
      Smooth (lift L (Cfg d m)) ε (R.Ul l) ((4*a)^l.length) := by
    induction l with
    | nil =>
      rw [Gate.Ul_nil,List.length_nil,pow_zero]
      exact one_smooth _ he
    | cons i l ih =>
      rw [Gate.Ul_cons,List.length_cons,pow_succ']
      exact (lift_at i hr).mul ih he
  simpa only [length_lI] using! hlist (lI m)

omit [NeZero m] [Nonempty α] [NeZero d] in
lemma source_estimate (hk : Periodic.Smooth K)
    (hl : ∀ i, (L i)ᴴ = L i) (he : 0 ≤ ε) {t : ℝ} (ht : t^2 ≤ 1)
    (hb : 0 ≤ b) (h₀ : Smooth (lift L (Fin d)) ε (K 0) a)
    (h₁ : ∀ n ≤ m, Smooth (lift L (Fin d)) ε
      (BoundaryRow.jet K (n+1)) (b*t^2)) :
    Jets (lift L (Fin d)) ε m (Displacement.source K) (2^m * (4*(a+b)*b)*t^2) := by
  intro i hi
  have hu := Jets.logarithmic hk he (lifted_herm hl) h₀ h₁ i hi
  refine hu.mono he ?_
  rw [mul_assoc (2^m),mul_assoc (4*(a+b))]
  gcongr
  exact mul_le_of_le_one_right hb ht

theorem tangent_smooth {c : Flows} (hc : Periodic.width c ≤ m)
    (h : Intertwines Q R K) (hl : ∀ i, (L i)ᴴ = L i) (he : 0 ≤ ε)
    (hr : Smooth (lift L (Fin (d^m))) ε (cellGate R m).R a)
    (hj : Jets (lift L (Fin d)) ε m (Displacement.source K) b) :
    Smooth (lift L (Fin (d^m))) ε (endpointTangent Q R K m c)
      (4*a*(16*chargeCost Q m c*b)) := by
  have ht := smooth_encode (correction_smooth Q hc hl he h.smooth hj)
  have hh := (hr.mul ht he).smul (-Complex.I)
  rwa [norm_neg,Complex.norm_I,one_mul] at hh

theorem cell_coupling (hv : 0 < V.cT) (hh : 0 < h) (Q : RationalSquare V)
    {c : Flows} (hc : Periodic.width c + 1 ≤ m) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u →
        ∃ E, Ends (Q.cellEnergy hc) (cellGate (P.gate u) m) P.T
          (fun i => cellSpin (V.T i) m) (alphabet P) (s:ℝ)⁻¹ (D*((s:ℝ)/u)^2) E := by
  obtain ⟨A,B,hA,hB,hg⟩ := Scaling.regular_gate_jets hv hh m
  let W := (4*A)^m
  let J := 2^m * (4*(A+B)*B)
  let D := 4*W*(4*W*(16*chargeCost Q m c*J))
  have hd := chargeCost_nonneg (Q:=Q) (m:=m) c
  have hD : 0 ≤ D := by unfold D W J; positivity
  refine ⟨D+1,by positivity,?_⟩
  intro α _ _ _ s P hs u hu
  let R := P.gate u
  let K := fun z => (P.gate (u-z)).R
  let t := (s:ℝ)/u
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu' := hs'.trans_le hu
  have ht : t^2 ≤ 1 := pow_le_one₀ (div_nonneg hs'.le hu'.le) ((div_le_one hu').mpr hu)
  have he : 0 ≤ (s:ℝ)⁻¹ := by positivity
  obtain ⟨hr,hj⟩ := hg P hs u hu
  have hm : Intertwines Q R K := P.intertwines Q u
  have hl := alphabet_herm P
  have h₀ : Smooth (lift (alphabet P) (Fin d)) (s:ℝ)⁻¹ (K 0) A := by
    unfold K
    rwa [sub_zero]
  have hg' := smooth_cell (R:=R) m he hr
  have hj' := source_estimate hm.smooth hl he ht hB.le h₀ (m:=m)
    (fun i hi => (hj i hi).mono he
      (div_le_self (by positivity) (show 1 ≤ (s:ℝ) by exact_mod_cast hs)))
  have ht' := tangent_smooth (Nat.le_of_succ_le hc) hm hl he hg' hj'
  have hv' (i : Fin N) : Commute (endpointTangent Q R K m c)
      (auxHom α _ (P.T i) + siteHom α _ (cellSpin (V.T i) m)) :=
    hm.endpoint_rotates (Nat.le_of_succ_le hc) (fun z => ((Q.labels.gate z).total i).symm)
      (P.rotate u i) (fun z => P.rotate (u-z) i)
  obtain ⟨E,hE⟩ := ends (η:=Q.cellEnergy hc) rfl (hm.relation (Nat.le_of_succ_le hc))
    P.hermT (fun i => cellSpin_star (V.herm i)) (fun i => rotate_group (P.rotate u i) m)
    hv' hl he hg' ht'
  refine ⟨E,hE.herm,hE.spin,fun x => (hE.bound x).mono he ?_,hE.slide⟩
  change 4*W*(4*W*(16*chargeCost Q m c*(J*t^2))) ≤ (D+1)*t^2
  unfold D
  linarith [sq_nonneg t]

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
