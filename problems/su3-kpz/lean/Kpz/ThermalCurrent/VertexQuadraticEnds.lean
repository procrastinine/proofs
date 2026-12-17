import Kpz.ThermalCurrent.VertexQuadraticPerturb
import Kpz.ThermalCurrent.VertexTrain
import Kpz.ThermalRegister.CurrentMatrix

/-!
# From a train relation to two fixed endpoint couplings

Subtracting a scalar multiple of the gate from the tangent does not
affect the train relation. After this subtraction the endpoint bounds
can be smaller by a whole power of the rapidity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {V : Fin N → One d} {h : ℝ}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}

variable {R : Gate α d} {H : Two d} {D : PairM α (Fin d)}
    {T : Fin N → Mat α} {b : ℝ}

structure Ends (η : Bond d) (R : Gate α d) (T : Fin N → Mat α) (V : Fin N → One d)
    (L : I → Mat α) (ε a : ℝ) (E : Bool → PairM α (Fin d)) : Prop where
  herm : ∀ t, (E t)ᴴ = E t
  spin : ∀ t i, Commute (E t) (auxHom α (Fin d) (T i) + siteHom α _ (V i))
  bound : ∀ t, Smooth (lift L (Fin d)) ε (E t) a
  slide : ∀ n, SemiconjBy R.Ug
    (free η α n + thA (endSite false n) (E false))
    (free η α n + thA (endSite true n) (E true))

omit [NeZero d] in
lemma shift (hr : TraceTrain.Relation H R D) (z : ℂ) :
    TraceTrain.Relation H R (D - z • R.R) := by
  rw [TraceTrain.Relation,hr]
  simp only [emb12_sub,emb13_sub,emb12_smul,emb13_smul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  abel

omit [DecidableEq α] in
lemma comm_star (hY : Yᴴ = Y) (hx : Commute X Y) : Commute Xᴴ Y := by
  have he := congrArg Matrix.conjTranspose hx.eq
  rw [conjTranspose_mul,conjTranspose_mul,hY] at he
  exact he.symm

lemma herm_smooth (hl : ∀ i, (L i)ᴴ = L i) (he : 0 ≤ ε) (hx : Smooth L ε X a) :
    Smooth L ε (Train.herm X) a := by
  refine ((hx.add (hx.adjoint hl)).smul ((2:ℂ)⁻¹)).mono he ?_
  rw [norm_inv,Complex.norm_ofNat]
  linarith

lemma one_smooth [Nonempty α] (L : I → Mat α) (he : 0 ≤ ε) :
    Smooth L ε 1 1 := by
  refine Smooth.of_bounds (by simp) (fun i => ?_) (fun i j => ?_)
  · simpa [ad_apply] using he
  · simpa [ad_apply] using sq_nonneg ε

theorem ends [Nonempty α] (he : η.h = toCfg H) (hr : TraceTrain.Relation H R D)
    (hT : ∀ i, (T i)ᴴ = T i) (hV : ∀ i, (V i)ᴴ = V i)
    (hR : ∀ i, Commute R.R (auxHom α (Fin d) (T i) + siteHom α _ (V i)))
    (hD : ∀ i, Commute D (auxHom α (Fin d) (T i) + siteHom α _ (V i)))
    (hl : ∀ i, (L i)ᴴ = L i) (hε : 0 ≤ ε)
    (ha : Smooth (lift L (Fin d)) ε R.R a)
    (hb : Smooth (lift L (Fin d)) ε D b) :
    ∃ E, Ends η R T V L ε (4*a*b) E := by
  let Z : Bool → PairM α (Fin d) := fun t => if t then D * R.Rᴴ else R.Rᴴ * D
  have hs (i) : (auxHom α (Fin d) (T i) + siteHom α (Fin d) (V i))ᴴ =
      auxHom α (Fin d) (T i) + siteHom α (Fin d) (V i) := by
    rw [conjTranspose_add,conjTranspose_auxHom,conjTranspose_siteHom,hT,hV]
  have hl' (j : I) : (lift L (Fin d) j)ᴴ = lift L (Fin d) j := by
    rw [lift,conjTranspose_auxHom,hl]
  have hc (t : Bool) (i) : Commute (Complex.I • Z t)
      (auxHom α (Fin d) (T i) + siteHom α _ (V i)) := by
    have hu := comm_star (hs i) (hR i)
    cases t
    · exact (hu.mul_left (hD i)).smul_left _
    · exact ((hD i).mul_left hu).smul_left _
  refine ⟨fun t => Train.herm (Complex.I • Z t),fun _ => Train.herm_star _,?_,?_,?_⟩
  · intro t i
    exact ((hc t i).add_left (comm_star (hs i) (hc t i))).smul_left _
  · intro t
    apply herm_smooth hl' hε
    have hu : Smooth (lift L (Fin d)) ε (Z t) (4*a*b) := by
      cases t
      · exact (ha.adjoint hl').mul hb hε
      · rw [show 4*a*b = 4*b*a by ring]
        exact hb.mul (ha.adjoint hl') hε
    exact (hu.smul Complex.I).mono hε (by simp)
  · intro n
    have hm (t : Bool) :
        thA (endSite t n) (Train.herm (Complex.I • Z t)) =
          Train.herm (Complex.I • thA (endSite t n) (Z t)) := by
      rw [Train.herm,Train.herm,map_smul,map_add,thA_conjTranspose,map_smul]
    rw [hm,hm]
    apply Train.herm_slide R.Ug_unitary.2 R.Ug_unitary.1 (free_herm η)
    have ht := hr.interval he n
    have hs' := Train.slide_of_tel (w:=1) (ht.trans (by rw [Complex.ofReal_one,one_smul]))
    rw [Complex.ofReal_one,mul_one] at hs'
    exact hs'

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
