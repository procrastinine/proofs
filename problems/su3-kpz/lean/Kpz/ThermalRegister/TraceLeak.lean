import Kpz.ThermalRegister.TraceRadius

/-!
# Leakage to the opposite half at arbitrary finite temperature

The bound uses the radius, the endpoint norm and a register-entry
commutator. The constant is uniform over all old and new register
spaces, gates and observables. No projection in an infinite-volume
operator algebra is needed.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Train

open Filter

variable {d : ℕ} [NeZero d]

/-- An estimate uniform over the two orientations and all valid
insertions. A bound on the endpoints applies to all three trains. -/
def Leakage (η : Bond d) (β B q P : ℝ) : Prop :=
  ∀ {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {R : Gate α d} {S : Gate γ d} {F : Gate (α × γ) d}
    (T : Train η R) (W : Train η S) (Z : Train η F) (b : Bool),
    T.B ≤ B → W.B ≤ B → Z.B ≤ B → W.FixedEnds → Z.FixedEnds →
    (∀ n, T.paired W b (edges n) (n+2) = Z.centre n) →
    ∀ {ε : ℝ}, T.B ≤ ε → EntryControl R ε →
    ∀ {r : ℕ} {A : CutSeries γ d} {M D : ℝ},
      1 ≤ r → (∀ᶠ n in atTop, Middle n r (A n)) → W.NormBound β A M →
      0 ≤ D → W.HalfBound β (!b) A D →
      Z.HalfBound β (!b) (fun n => insertSide R b (n+2) (A n))
        (P * (D + (r * ε + (1/q)^r) * M))

theorem uniform_leakage (η : Bond d) (β B : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    ∃ P : ℝ, 0 ≤ P ∧ Leakage η β B q P := by
  obtain ⟨K,hK,C,hC,h⟩ := box_comparison η β B hq
  let L := radiusPrice η β B K C
  let P := testPrice η β B q L
  have hL : 0 ≤ L := radiusPrice_nonneg η β B K hC.le
  have hP : 0 ≤ P := testPrice_nonneg η β B hq hL
  refine ⟨P,hP,?_⟩
  intro α γ _ _ _ _ _ _ R S F T W Z b hT hW hZ hw hz heq ε hε hc r A M D hr ha hm hd ht a hpa
  have he := (T.local_term 0 b).nonneg.trans hε
  have hq' : 0 < q := by linarith
  let x := (r:ℝ) * ε + (1/q)^r
  have hx : 0 ≤ x := by unfold x; positivity
  let δ := a / (P*(1+x)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop (K*r),ha,hm δ hδ,ht δ hδ] with n hn hs hm' ht'
  have h₀ : W.WindowMatch β r (K*r) n (C*(1/q)^r) :=
    h W hw hW hr le_rfl le_rfl hn
  have h₁ : Z.WindowMatch β r (K*r) n (C*(1/q)^r) :=
    h Z hz hZ hr le_rfl le_rfl hn
  have hrm : r ≤ K*r := by simpa using Nat.mul_le_mul_right r hK
  have h₂ := T.full_opposite W β b hT hW hZ hz heq hc he (by positivity) h₀ h₁
    hq hr hrm hn hL (radius_bound η β B K hC.le hr hq hε he) hs hm'
    (add_nonneg hd hδ.le) ht'
  exact h₂.mono (leak_allowance (x:=D) (y:=M) hP hx hpa rfl)

end Kpz.ThermalTransport.Train
