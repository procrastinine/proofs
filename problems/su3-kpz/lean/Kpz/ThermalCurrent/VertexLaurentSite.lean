import Kpz.ThermalCurrent.VertexLaurentGate

/-!
# Placing a gate on an arbitrary physical interval

The embedding preserves the register coefficients and inserts zeros
in the entries that change a spectator. In particular the estimates
do not need any dimension bound on a register.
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

open Kpz.ThermalRegister
open Quadratic

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]

def place (j : Fin m) : Table β (Fin d) →ₐ[ℂ] Table β (Cfg d m) where
  toFun R := table fun t => thA j (pack t R)
  map_zero' := pack_ext fun t => by rw [pack_table,map_zero,map_zero,map_zero]
  map_one' := pack_ext fun t => by rw [pack_table,map_one,map_one,map_one]
  map_add' _ _ := pack_ext fun t => by simp only [pack_table,map_add]
  map_mul' _ _ := pack_ext fun t => by simp only [pack_table,map_mul]
  commutes' z := pack_ext fun t => by
    rw [pack_table,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]

variable {j : Fin m} {R : Table β (Fin d)} {U : Table (Pair α β) (Fin d)}
    {D : Fin N → Mat (Fin d)} {J : Noise τ β N} {c : I → ℂ}

lemma pack_place (t : I) (j : Fin m) (R : Table β (Fin d)) :
    pack t (place j R) = thA j (pack t R) := rfl

lemma place_apply (j : Fin m) (R : Table β (Fin d)) (x y : Cfg d m) :
    place j R x y = if y = Function.update x j (y j) then R (x j) (y j) else 0 := by
  ext t a b
  change (if y = Function.update x j (y j) then R (x j) (y j) t a b else 0) = _
  split <;> rfl

lemma place_adj (j : Fin m) (R : Table β (Fin d)) :
    place j (star R) = star (place j R) := by
  apply pack_ext
  intro t
  rw [pack_place,pack_star,pack_star,pack_place,thA_conjTranspose]

lemma place_scale (j : Fin m) (c : I → ℂ) (R : Table β (Fin d)) :
    place j (c • R) = c • place j R := by
  apply pack_ext
  intro t
  rw [pack_place,pack_scale,pack_scale,pack_place,map_smul]

lemma place_scalar (j : Fin m) (X : Family β) :
    place j (Matrix.scalar (Fin d) X) = Matrix.scalar (Cfg d m) X := by
  apply pack_ext
  intro t
  rw [pack_place,pack_scalar,pack_scalar,thA_aux]

lemma place_fixed (j : Fin m) (X : Mat (Fin d)) :
    place j (fixed β X) = fixed β (loc j X) := by
  apply pack_ext
  intro t
  rw [pack_place,pack_fixed,pack_fixed,thA_site]

lemma place_fresh (j : Fin m) (R : Table β (Fin d)) :
    place j (freshTable α R) = freshTable α (place j R) := by
  ext x y : 1
  rw [fresh_apply,place_apply,place_apply]
  split
  · exact fresh_apply ..
  rw [map_zero]

lemma place_average (j : Fin m) (U : Table (Pair α β) (Fin d)) :
    place j (average U) = average (place j U) := by
  ext x y : 1
  rw [average_apply,place_apply,place_apply]
  split
  · exact average_apply ..
  rw [map_zero]

lemma place_crossed (j : Fin m) (U : Table (Pair α β) (Fin d)) :
    place j (crossed M U) = crossed M (place j U) := by
  ext x y : 1
  change place j (crossed M U) x y = M.act (place j U x y)
  rw [place_apply,place_apply]
  split
  · rfl
  rw [map_zero]

lemma Blended.placed (h : Blended B M k U) (j : Fin m) : Blended B M k (place j U) := by
  intro x y
  rw [place_apply]
  split
  · exact h _ _
  exact .zero

lemma Stable.placed (h : Stable B M U) (j : Fin m) : Stable B M (place j U) :=
  ⟨h.base.placed j,by rw [← place_crossed,← map_sub]; exact h.shift.placed j⟩

lemma Fine.placed (h : Fine B τ k n U) (j : Fin m) : Fine B τ k n (place j U) := by
  intro x y
  rw [place_apply]
  split
  · exact h _ _
  exact .zero

lemma TableBound.placed (h : TableBound τ n R) (j : Fin m) :
    TableBound τ n (place j R) := by
  intro x y
  rw [place_apply]
  split
  · exact h _ _
  exact .zero

lemma place_lead (j : Fin m) (J : Noise τ β N) (D : Fin N → Mat (Fin d)) (c : I → ℂ) :
    place j (J.lead D c) = J.lead (fun a => loc j (D a)) c := by
  simp only [Noise.lead,Noise.symbol,map_add,map_sum,map_mul,place_scale,map_one,place_fixed,
    place_scalar]

lemma Sweep.placed (hs : Sweep B M J D R c) (j : Fin m) :
    Sweep B M J (fun a => loc j (D a)) (place j R) c := by
  refine ⟨⟨?_,?_,hs.lead.scale,hs.lead.skew,?_,?_⟩,?_⟩
  · rw [← place_adj,← map_mul,hs.lead.unit,map_one]
  · intro a
    rw [conjTranspose_loc,hs.lead.herm]
  · simpa only [map_sub,map_one,place_lead] using hs.lead.first.placed j
  · obtain ⟨z,hz⟩ := hs.lead.asym
    exact ⟨z,by simpa only [map_sub,map_one,place_scale,place_average,place_fresh,place_adj]
      using hz.placed j⟩
  · rw [← place_fresh]
    exact hs.stable.placed j

end Kpz.ThermalCurrent.Laurent
