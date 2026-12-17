import Kpz.ThermalCurrent.VertexQuadraticActive

/-!
# The entrance law and signed current pairings

Both observables are evaluated in the same stationary input state.
The free suffix feeds into the later observable only after it passes
the end of the marked portion.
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


variable (η : Bond d) (β : ℝ) (R : Gate α d) (Q ρ : Mat α) (O : Insertion d)


/-- A current has zero expectation on a complete mark. For spin cuts,
we only use nonnegative lags and need no additional hypothesis. -/
def centered : Insertion d → Prop
  | .spin => True
  | .current X => ∀ b : Mark, ntr (Mark.matrix η β b *
      padL d 0 (Mark.width b) (Mark.left b) 2 X) = 0

variable {η β R Q ρ O} {j : ℤ} {b : Mark} {l r : ℕ}

omit [Nonempty α] in
private lemma mark_zero {Y : Obs d 2} (h : centered η β (.current Y)) (b : Mark) (k : ℕ) :
    ntr (tensor (Mark.matrix η β b) (freeState η β k) *
      (padL d 0 (Mark.width b+k) (Mark.left b) 2 Y)ᴴ) = 0 := by
  have he : ntr (Mark.matrix η β b *
      (padL d 0 (Mark.width b) (Mark.left b) 2 Y)ᴴ) = 0 := by
    have ht := ntr_conjTranspose (Mark.matrix η β b *
      padL d 0 (Mark.width b) (Mark.left b) 2 Y)
    have hm : (Mark.matrix η β b)ᴴ = Mark.matrix η β b :=
      (Matrix.nonneg_iff_posSemidef.mp (Mark.nonnegative η β b)).isHermitian.eq
    rw [conjTranspose_mul,hm,ntr_mul_comm,show ntr (Mark.matrix η β b *
      padL d 0 (Mark.width b) (Mark.left b) 2 Y) = 0 from h b,star_zero] at ht
    exact ht
  have hx := tensor_front (Mark.matrix η β b)
    (padL d 0 (Mark.width b) (Mark.left b) 2 Y)ᴴ (freeState η β k)
    (freeState_normalized η β _)
  rw [front,Kpz.Experiment.pad_adjoint,pad_nested (by omega) (Mark.bounds b),zero_add,he] at hx
  exact hx

lemma reduced_ambient (D : ∀ n : ℕ, Joint α d n)
    (hz : centered η β O) (ha : O.allows j) (hl : Mark.left b ≤ l)
    (hr : Mark.right b ≤ r) (hb : j ≤ (r:ℤ)+1) :
    let P := Mark.ambient η β l r b
    let k := l - Mark.left b
    reduced D k (jointTest R Q O l j P.len) P.mat =
      receive D R (active η β R Q O b j (later η β R Q b j r)) k (freeState η β k) := by
  unfold Mark.ambient
  rw [Insertion.segment_eq]
  change reduced D (l-Mark.left b)
    (jointTest R Q O l j ((l-Mark.left b)+(Mark.width b+(r-Mark.right b))))
    (tensor (freeState η β (l-Mark.left b))
      (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b)))) = _
  have he : l - Mark.left b + Mark.left b = l := Nat.sub_add_cancel hl
  have h₁ : Mark.left b + 2 ≤ Mark.width b + (r-Mark.right b) :=
    (Mark.bounds b).trans (Nat.le_add_right _ _)
  rcases lt_or_ge j (-(Mark.left b:ℤ)) with h | h
  · cases O with
    | spin =>
      change 0 ≤ j at ha
      omega
    | current Y =>
      have hg := reduce_zero (D:=D) R Q (freeState η β (l-Mark.left b))
        (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b))) h₁ h Y
        (mark_zero hz _ _)
      rw [he] at hg
      rw [hg,active,ite_eq_left h,receive,tested_apply,registerSweep,map_zero,
        Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_zero,map_zero,ntr_zero]
  · have h₂ : (Mark.left b:ℤ)+1+j ≤ ((Mark.width b+(r-Mark.right b):ℕ):ℤ) := by
      unfold Mark.width
      omega
    have hg := reduce_inside (D:=D) R Q O (freeState η β (l-Mark.left b))
      (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b))) h₁ h h₂
    rw [he,marked_output η β R Q O hr h hb] at hg
    exact hg

theorem Localized.observation (h : Localized D C δ) (S : Scale (Z η β))
    (hm : Forgets η β R ρ) {z : ℂ} (hz : Tendsto (mass η β D) atTop (𝓝 z))
    (hne : z ≠ 0) {l r : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hr : Tendsto r atTop atTop) (hO : Endpoint.centered η β O) (ha : O.allows j) :
    Tendsto (fun i => observe η β D (jointTest R Q O (l i) j (l i+r i+2))) atTop
      (𝓝 (pairSeries η β (law η β S) R Q ρ O j)) := by
  let X := fun b i => active η β R Q O b j (later η β R Q b j (r i))
  let Y := fun b => active η β R Q O b j (suffix η β R Q (j-Mark.endpoint b).toNat)
  have he : ∀ b, Tendsto (X b) atTop (𝓝 (Y b)) := by
    intro b
    have ht : Tendsto (fun i => r i-Mark.right b) atTop atTop :=
      tendsto_atTop.2 (fun k => by
        filter_upwards [hr.eventually (eventually_ge_atTop (k+Mark.right b))] with i hi
        omega)
    exact ((active_continuous η β R Q O b j).tendsto _).comp
      ((suffix_tendsto η β R Q _).comp ht)
  have hf := h.marked S hm hz hne hl hr (fun i => jointTest R Q O (l i) j) X Y
    (mul_nonneg (O.size_nonneg Q) (norm_nonneg Q))
    (fun _ _ h => jointTest_norm R Q O j h) he (fun b => by
      filter_upwards [hl.eventually (eventually_ge_atTop (Mark.left b)),
        hr.eventually (eventually_ge_atTop (Mark.right b)),
        hr.eventually (eventually_ge_atTop j.toNat)] with i h₁ h₂ h₃
      exact reduced_ambient D hO ha h₁ h₂ (by omega))
  convert hf using 2
  unfold pairSeries
  refine tsum_congr fun b => ?_
  unfold Y active
  split_ifs
  · rw [Matrix.mul_zero,ntr_zero]
  · rfl
  · rfl

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
