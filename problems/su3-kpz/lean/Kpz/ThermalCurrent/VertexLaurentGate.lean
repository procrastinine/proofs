import Kpz.ThermalCurrent.VertexLaurentSource

/-!
# The leading action of a fresh quadratic gate

Rotation invariance gives the scalar expectation by Schur's lemma.
The remaining input is the one-gate expansion at large rapidity,
uniform in the size of the auxiliary representation.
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

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]

open Kpz.Rows.Finite

private lemma scalar_trace {γ : Type} [Fintype γ] [DecidableEq γ]
    (P : ScaledRow V γ k h) (u : ℝ) :
    ∃ z : ℂ, ptrA (P.gate u).R = z • 1 := by
  apply V.irred
  intro a
  have hx := congrArg ptrA (P.rotate u a).eq
  change ptrA ((P.gate u).R * (auxHom γ _ (P.T a) + siteHom γ _ (V.T a))) =
    ptrA ((auxHom γ _ (P.T a) + siteHom γ _ (V.T a)) * (P.gate u).R) at hx
  rw [mul_add,add_mul,Kpz.Rows.ptrA_add,Kpz.Rows.ptrA_add] at hx
  simp only [ptrA_aux_mul,ptrA_siteHom_mul,ptrA_mul_siteHom] at hx
  exact add_left_cancel hx

private lemma avg_fixed {R : Table β ι}
    (hs : ∀ t, ∃ z : ℂ, ptrA (pack t R) = z • 1) :
    ∃ z : I → ℂ, average (freshTable α R) = z • 1 := by
  choose z hz using hs
  refine ⟨z,?_⟩
  have hm : ∀ i j, mean (R i j) = fun t => (z t • (1:Mat ι)) i j := by
    intro i j
    ext1 t
    have h := congrArg (fun X : Mat ι => X i j) (hz t)
    change ntr (blkM (pack t R) i j) = _
    simpa only [ptrA,blkM,ntr,Matrix.trace,Matrix.diag_apply,Matrix.of_apply] using h
  ext i j : 1
  rw [average_apply,fresh_apply,expect_mean,hm,Matrix.smul_apply,Matrix.one_apply]
  simp only [Matrix.smul_apply,Matrix.one_apply]
  ext1 t
  split <;> simp

namespace Source

variable (P : Source V β h) (τ : Scale I)

def actual (t : I) := (P.gate t).gate (P.speed τ t)

def gateTable := table fun t => (P.actual τ t).R

lemma unit_left : star (P.gateTable τ) * P.gateTable τ = 1 := by
  apply pack_ext
  intro t
  rw [map_mul,pack_star,gateTable,pack_table,map_one]
  exact (P.actual τ t).unit_left

lemma unit_right : P.gateTable τ * star (P.gateTable τ) = 1 := by
  apply pack_ext
  intro t
  rw [map_mul,pack_star,gateTable,pack_table,map_one]
  exact (P.actual τ t).unit_right

lemma rotate (a : Fin N) : Commute (P.gateTable τ) (jointSpin P.spin V.T a) := by
  apply pack_ext
  intro t
  rw [map_mul,map_mul,jointSpin,map_add,pack_fixed,pack_scalar,gateTable,pack_table]
  exact ((P.gate t).rotate (P.speed τ t) a).eq

def phase (t : I) : ℂ := (τ.value t:ℂ) * ((P.s t:ℂ)⁻¹ * (P.gate t).c)

lemma phase_bound (hh : 0 < h) : Bound τ 1 (P.phase τ) := by
  refine ⟨h,hh.le,fun t => ?_⟩
  rw [phase,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (τ.pos t),pow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right ((P.gate t).norm_scalar (P.pos t)) (τ.pos t).le

lemma phase_skew : star (P.phase τ) = -P.phase τ := by
  ext1 t
  change star ((τ.value t:ℂ) * ((P.s t:ℂ)⁻¹ * (P.gate t).c)) = -((τ.value t:ℂ) * ((P.s t:ℂ)⁻¹ * (P.gate t).c))
  rw [star_mul',star_mul',(P.gate t).skew]
  simp

variable [NeZero d] (hh : 0 < h)

lemma lead_value (t : I) :
    pack t ((P.noise τ hh).lead (-V.T) (P.phase τ)) =
      (τ.z t) • (P.s t:ℂ)⁻¹ • (P.gate t).lin := by
  have ht (a : Fin N) : pack t (fixed β ((-V.T) a) *
      Matrix.scalar (Fin d) ((P.noise τ hh).F a)) =
      (τ.z t * Complex.I * ((P.s t:ℂ)⁻¹)) • ((P.gate t).T a ⊗ₖ V.T a) := by
    rw [scalar_fixed (X := (P.noise τ hh).F a) ((-V.T) a) |>.symm]
    change pack t (bead ((P.noise τ hh).F a) ((-V.T) a)) = _
    rw [pack_bead,Pi.neg_apply,← neg_one_smul ℂ (V.T a)]
    simp only [noise,fresh,ScaledRow.letter,smul_kronecker,kronecker_smul]
    module
  rw [Noise.lead,Noise.symbol,map_add,map_sum,pack_scale,map_one]
  simp only [ht,← Finset.smul_sum]
  unfold ScaledRow.lin Mixed.leading phase Scale.z
  simp only [auxHom_apply,siteHom_apply,← mul_kronecker_mul,mul_one,one_mul]
  module

theorem leading : Leading B (P.noise τ hh) (-V.T) (P.gateTable τ) (P.phase τ) := by
  refine ⟨P.unit_right τ,fun a => by simp [V.herm],P.phase_bound τ hh,P.phase_skew τ,?_,?_⟩
  · intro i j
    refine ⟨h*(2+h),by positivity,fun t => ?_⟩
    have he := (P.gate t).expansion_bound (P.pos t) (P.speed_ge τ t)
    rw [← pack_block (P.gateTable τ - 1 - (P.noise τ hh).lead (-V.T) (P.phase τ)) t i j,
      map_sub,map_sub,map_one,P.lead_value τ hh,gateTable,pack_table]
    rw [P.ratio τ t] at he
    exact (Kpz.ThermalVertex.norm_entry i j _).trans he
  · obtain ⟨z,hz⟩ := avg_fixed (α:=α) (R:=P.gateTable τ)
      (fun t => scalar_trace (P.gate t) (P.speed τ t))
    have hstar : ∀ U : Table (Pair α β) (Fin d), average (star U) = star (average U) := by
      intro U
      ext i j : 1
      exact expect_dagger (U j i)
    refine ⟨z-star z,?_⟩
    rw [map_sub,map_sub,fresh_star,hstar,hz,table_star_scale,star_one,sub_smul,sub_self]
    exact fun _ _ => .zero

end Source
end Kpz.ThermalCurrent.Laurent
