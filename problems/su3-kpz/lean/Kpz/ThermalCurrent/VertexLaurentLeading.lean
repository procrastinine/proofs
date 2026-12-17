import Kpz.ThermalCurrent.VertexLaurentAction

/-!
# A sufficient condition for the Casimir expansion

The fresh gate is unitary with a controlled linear term. Its skew part
has scalar expectation through second order. These two facts determine
the mean quadratic term without specifying a second order approximation
to the whole gate.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D L : Table α ι} {R S T : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

structure Leading (B : ∀ i, Series (α i) d) (J : Noise τ β N) (D : Fin N → Mat ι)
    (R : Table β ι) (c : I → ℂ) : Prop where
  unit : R * star R = 1
  herm : ∀ a, (D a)ᴴ = D a
  scale : Bound τ 1 c
  skew : star c = -c
  first : TableBound τ 2 (R - 1 - J.lead D c)
  asym : ∃ z : I → ℂ, Fine B τ 0 3 (average (freshTable α (R - star R)) - z • 1)

namespace Fine

lemma left_mul (hu : Fine B τ 0 n U) (hw : Fine B τ k m W) : Fine B τ k (n+m) (U*W) := by
  simpa only [Nat.zero_add] using hu.mul hw

lemma right_mul (hu : Fine B τ k n U) (hw : Fine B τ 0 m W) : Fine B τ k (n+m) (U*W) := by
  simpa only [Nat.add_zero] using hu.mul hw

lemma half (hu : Fine B τ k n (U+U)) : Fine B τ k n U := by
  have h := hu.const ((2:ℂ)⁻¹)
  rwa [show (2:ℂ)⁻¹ • (U+U) = U by module] at h

end Fine

lemma half_difference {X Y Z : Family (Pair α β)}
    (hx : Homogeneous B τ k n (X+X-Y-Y-(Z+Z))) :
    Homogeneous B τ k n (X-Y-Z) := by
  have hu : X-Y-Z = ((fun _ : I => (2:ℂ)⁻¹) • (X+X-Y-Y-(Z+Z))) := by
    change X-Y-Z = (2:ℂ)⁻¹ • (X+X-Y-Y-(Z+Z))
    module
  rw [hu]
  exact (hx.scale (Bound.const _)).weaken (by omega)

namespace Leading

variable (hr : Leading B J D R c)
include hr

lemma linear : TableBound τ 1 (R - 1) := by
  have hx := (hr.first.mono (by decide : 1 ≤ 2)).add (J.lead_bound hr.scale D)
  rwa [sub_add_cancel] at hx

lemma bounded : TableBound τ 0 R := by
  have hx := (hr.linear.mono (by decide : 0 ≤ 1)).add .one
  rwa [sub_add_cancel] at hx

lemma term (ha : Fine B τ k 0 (earlierTable β A)) :
    Fine B τ k 1
      (freshTable α (J.lead D c)*earlierTable β A - earlierTable β A*freshTable α (J.lead D c)) :=
  ((J.lead_bound hr.scale D).fresh.left_mul ha).sub (ha.right_mul (J.lead_bound hr.scale D).fresh)

omit hr in
private lemma gate_identity {R X K : Table (Pair α β) ι} (hu : R*star R = 1) :
    R*X*star R - X - (K*X-X*K) =
    (R-1-K)*X-X*(R-1-K)+((R-1)*X-X*(R-1))*star (R-1) := by
  rw [star_sub,star_one]
  have hx : X*R*star R = X := by rw [mul_assoc,hu,mul_one]
  calc
    _ = R*X*star R - X*R*star R - (K*X-X*K) := by rw [hx]
    _ = _ := by noncomm_ring

lemma displacement (ha : Fine B τ k 0 (earlierTable β A)) :
    Fine B τ k 2
      (freshTable α R*earlierTable β A*star (freshTable α R) - earlierTable β A -
        (freshTable α (J.lead D c)*earlierTable β A - earlierTable β A*freshTable α (J.lead D c))) := by
  have hu : freshTable α R*star (freshTable α R) = 1 := by
    rw [← fresh_star,← map_mul,hr.unit,map_one]
  have h₂ : Fine B τ 0 2 (freshTable α R - 1 - freshTable α (J.lead D c)) := by
    simpa only [map_sub,map_one] using hr.first.fresh (B := B)
  have h₁ : Fine B τ 0 1 (freshTable α R-1) := by
    simpa only [map_sub,map_one] using hr.linear.fresh (B := B)
  rw [gate_identity hu]
  exact ((h₂.left_mul ha).sub (ha.right_mul h₂)).add
    (((h₁.left_mul ha).sub (ha.right_mul h₁)).right_mul h₁.adj)

omit hr in
private def quad (U X W : Table (Pair α β) ι) := U*X*W+U*X*W-U*W*X-X*(U*W)

omit hr in
private lemma quad_bound (hu : Fine B τ 0 n U) (hw : Fine B τ 0 m W)
    (hx : Fine B τ k 0 H) : Fine B τ k (n+m) (quad U H W) := by
  have hx' := (hu.left_mul hx).right_mul hw
  have ht := (hu.mul hw)
  exact ((hx'.add hx').sub (ht.left_mul hx)).sub ((hx.right_mul ht).mono (by omega))

omit hr in
private lemma second_identity {R X K : Table (Pair α β) ι} (hu : R*star R = 1)
    (hk : star K = -K) :
    let Y := R*X*star R
    let L := K*(K*X-X*K)-(K*X-X*K)*K
    Y+Y-X-X-L =
      ((R-star R)*X-X*(R-star R)) +
      quad (R-1-K) X (star (R-1)) + quad K X (star (R-1-K)) := by
  dsimp only [quad]
  have hx : (R-1)*star (R-1) = 1+1-R-star R := by
    rw [star_sub,star_one,sub_mul,mul_sub,hu]
    noncomm_ring
  rw [star_sub (R-1),hk]
  calc
    _ = ((R-star R)*X-X*(R-star R)) +
        ((R-1)*X*star (R-1)+(R-1)*X*star (R-1)-(R-1)*star (R-1)*X-X*((R-1)*star (R-1))) -
        (K*(K*X-X*K)-(K*X-X*K)*K) := by rw [hx,star_sub,star_one]; noncomm_ring
    _ = _ := by noncomm_ring

lemma antisymmetric (ha : Fine B τ k 0 (earlierTable β A)) :
    Fine B τ k 3 (average ((freshTable α R-star (freshTable α R))*earlierTable β A -
      earlierTable β A*(freshTable α R-star (freshTable α R)))) := by
  obtain ⟨z,hz⟩ := hr.asym
  rw [map_sub,fresh_star] at hz
  have hx := (hz.left_mul ha).sub (ha.right_mul hz)
  rw [sub_mul,mul_sub,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    sub_sub_sub_cancel_right] at hx
  rw [map_sub,average_right,average_left]
  exact hx

lemma jet (ha : Fine B τ k 0 (earlierTable β A)) (i j : ι) :
    Jet B J k (entryData D A i j)
      ((freshTable α R*earlierTable β A*star (freshTable α R)) i j) := by
  refine ⟨ha i j,?_,?_,?_⟩
  · rw [← J.linear_action D c]
    exact hr.term ha i j
  · rw [← J.linear_action D c]
    exact hr.displacement ha i j
  have hu : freshTable α R*star (freshTable α R) = 1 := by
    rw [← fresh_star,← map_mul,hr.unit,map_one]
  have hk : star (freshTable α (J.lead D c)) = -freshTable α (J.lead D c) := by
    rw [← fresh_star,J.lead_skew hr.herm hr.skew,map_neg]
  have h₂ : Fine B τ 0 2 (freshTable α R - 1 - freshTable α (J.lead D c)) := by
    simpa only [map_sub,map_one] using hr.first.fresh (B := B)
  have h₁ : Fine B τ 0 1 (freshTable α R-1) := by
    simpa only [map_sub,map_one] using hr.linear.fresh (B := B)
  have he := ((hr.antisymmetric ha).add (quad_bound h₂ h₁.adj ha).avg).add
    (quad_bound (J.lead_bound hr.scale D).fresh h₂.adj ha).avg
  rw [← map_add,← map_add,← second_identity hu hk] at he
  have hf := he i j
  rw [map_sub,map_sub,map_sub,map_add,average_earlier,Matrix.sub_apply,Matrix.sub_apply,
    Matrix.sub_apply,Matrix.add_apply,J.double_action] at hf
  exact half_difference hf

end Leading
end Kpz.ThermalCurrent.Laurent
