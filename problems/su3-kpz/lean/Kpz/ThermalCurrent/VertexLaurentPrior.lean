import Kpz.ThermalCurrent.VertexLaurentFresh

/-!
# A register crossing gives the exact three recursions

Here both the physical basis and the number of earlier registers can
be arbitrary. The crossing is imposed only on a single physical site.
In particular the size of the later observation window does not enter
the formal power series.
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


abbrev RowsAt (α : I → Type) (d : ℕ) := ∀ t, Row (α t) (Fin d)

def old (F : RowsAt α d) : ∀ t, Series (α t) d := fun t => coefficients (F t)

structure Prior (F : RowsAt α d) (M : Exchange α β)
    (P : Source V β h) (τ : Scale I) : Prop where
  start : ∀ t, PowerSeries.coeff 0 (F t) = 1
  pass : ∀ t, Crosses (M.U t) (F t) (numerator (P.gate t) (τ.value t)⁻¹ (τ.value t))

variable {F : RowsAt α d} {P : Source V β h}

def front (M : Exchange α β) (t : I) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  auxHom (α t × β t) ι (M.U t)

lemma front_unit (M : Exchange α β) (t : I) :
    (front M t ι)ᴴ * front M t ι = 1 := by
  rw [front,conjTranspose_auxHom,← map_mul,show (M.U t)ᴴ * M.U t = 1 from congrFun M.unit t,
    map_one]

lemma front_inverse (M : Exchange α β) (t : I) :
    front M t ι * (front M t ι)ᴴ = 1 := by
  rw [front,conjTranspose_auxHom,← map_mul,show M.U t * (M.U t)ᴴ = 1 from congrFun M.inverse t,
    map_one]

lemma pack_prior (t : I) (F : RowsAt α d) (k : ℕ) :
    pack t (earlier (old F) β k) = PowerSeries.coeff k (liftL (α t) (β t) (Fin d) (F t)) := by
  rw [liftL,PowerSeries.coeff_map]
  rfl

lemma pack_hat (t : I) (M : Exchange α β) (Z : Blocks α β d) :
    pack t (hat M Z) = Formal.twist (front M t (Fin d)) (front M t (Fin d))ᴴ (pack t Z) :=
  pack_crossed t Z

lemma pack_fresh (t : I) (X : Table β ι) :
    pack t (freshTable α X) = Mixed.right (α t) (β t) ι (pack t X) := rfl

lemma pack_old (t : I) (X : Table α ι) :
    pack t (earlierTable β X) = Mixed.left (α t) (β t) ι (pack t X) := rfl

namespace Prior

variable (H : Prior F M P τ)

include H

lemma identity (t : I) :
    let X := liftL (α t) (β t) (Fin d) (F t)
    let Y := Formal.quad (pack t (freshTable α (P.slopeTable τ)))
      (pack t (freshTable α (P.baseTable τ)))
    PowerSeries.C (front M t (Fin d)) * X * Y =
      Y * X * PowerSeries.C (front M t (Fin d)) := by
  have hc := H.pass t
  unfold Crosses numerator liftR at hc
  rw [Formal.map_quad] at hc
  dsimp only
  rw [pack_fresh,pack_fresh,P.pack_base τ t]
  exact hc

lemma initial (t : I) :
    PowerSeries.coeff 0 (liftL (α t) (β t) (Fin d) (F t)) = 1 := by
  rw [liftL,PowerSeries.coeff_map,H.start,map_one]

lemma braid [NeZero d] (hv : 0 < V.cT) (hh : 0 < h) :
    Braid (old F) M (freshTable α (P.baseTable τ)) (freshTable α (P.slopeTable τ))
      (freshTable α (P.inverseTable τ)) := by
  have hg := (P.leading (B:=old F) τ hv hh).bounded
  refine ⟨fresh_level (.scale (P.scalar_bounded τ) hg),fresh_level (P.slope_bounded τ),
    fresh_level (.scale (P.inverse_bounded τ) hg.adj),?_,?_,?_,?_⟩
  · rw [← map_mul,Source.baseTable,Source.inverseTable,smul_mul_assoc,mul_smul_comm,
      P.unit_right τ,smul_smul]
    have hi : P.scalar τ * (P.scalar τ)⁻¹ = 1 := by
      ext1 t
      exact mul_inv_cancel₀ (P.scalar_nonzero τ t)
    rw [hi,one_smul,map_one]
  · apply pack_ext
    intro t
    rw [map_sub,map_sub,pack_hat,pack_hat,pack_prior]
    exact Formal.twist_first (H.identity t) (front_inverse M t) (H.initial t)
  · apply pack_ext
    intro t
    simp only [map_sub,map_add,map_mul,pack_hat,pack_prior]
    exact Formal.twist_second (H.identity t) (front_inverse M t) (front_unit M t) (H.initial t)
  · intro k _
    apply pack_ext
    intro t
    simp only [map_add,map_mul,pack_hat,pack_prior]
    exact Formal.twist_step (H.identity t) (front_inverse M t) (front_unit M t) k

lemma stable [NeZero d] (hv : 0 < V.cT) (hh : 0 < h) :
    Stable (old F) M (freshTable α (P.gateTable τ)) := by
  have hs : Blended (old F) M 1 (crossed M (freshTable α (P.baseTable τ)) -
      freshTable α (P.baseTable τ)) := (H.braid hv hh).constant_shift
  refine ⟨((P.leading (B:=old F) τ hv hh).bounded.blended _ _),?_⟩
  have he := Blended.scaled (P.inverse_bounded τ) hs
  have hscale (U : Blocks α β d) (z : I → ℂ) :
      z • crossed M U = crossed M (z • U) := by
    apply pack_ext
    intro t
    rw [pack_scale,pack_crossed,pack_crossed,pack_scale,Matrix.mul_smul,Matrix.smul_mul]
  have hi : (P.scalar τ)⁻¹ * P.scalar τ = 1 := by
    ext1 t
    exact inv_mul_cancel₀ (P.scalar_nonzero τ t)
  rw [smul_sub,hscale,Source.baseTable,fresh_scale,smul_smul,hi,one_smul] at he
  exact he

lemma passage [NeZero d] (hv : 0 < V.cT) (hh : 0 < h)
    (T : Fin N → Family α) (ht : ∀ a t, (T a t)ᴴ = T a t)
    (hc : ∀ t a k, Commute (PowerSeries.coeff k (F t)) (Mixed.pair (T a t) (V.T a))) :
    Passage (old F) M (P.noise τ hv hh) T V.T (P.gateTable τ) (P.phase τ) := by
  refine ⟨P.leading τ hv hh,fun a => funext (ht a),?_,_,_,_,H.braid hv hh,?_⟩
  · intro k _ a
    apply pack_ext
    intro t
    rw [map_mul,map_mul,map_add,pack_scalar,pack_fixed]
    exact (hc t a k).symm.eq
  intro k _
  have hi : P.scalar τ * (P.scalar τ)⁻¹ = 1 := by
    ext1 t
    exact mul_inv_cancel₀ (P.scalar_nonzero τ t)
  rw [Source.baseTable,Source.inverseTable,fresh_scale,fresh_scale,fresh_star,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,hi,one_smul]

end Prior
end Kpz.ThermalCurrent.Laurent
