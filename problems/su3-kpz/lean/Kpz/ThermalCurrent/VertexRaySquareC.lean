import Kpz.ThermalCurrent.VertexRayStepC
import Kpz.ThermalCurrent.VertexRayColumns
import Kpz.ThermalCurrent.VertexPowerJoint
import Kpz.ThermalCurrent.VertexRayResolution

/-!
# The physical square of a fundamental symplectic representation

The top sector is symmetric. Each edge flips interchange sign and
column parity simultaneously, so connectedness propagates the
interchange formula to all sectors. The quadratic Casimir then gives
the separable two-coordinate spectrum.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable {i j a b : Fin n} {k l p : J} {y z : Matrix (Fin d) Unit ℂ}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)

variable {F : Type} [Fintype F] {T : TensorSquare V F} {wt : F → Fin n → ℝ}
    (P : T.pair.HighestSectors U U.H U.E wt)

lemma top_label {u v : ℕ} (hr : r ≤ n) (hd : 0 < δ)
    (hv : v ≤ u) (hu : u ≤ r)
    (he : Columns.weight n δ u v = fundamental n δ r + fundamental n δ r) :
    u = r ∧ v = 0 := by
  by_contra hn
  let t : Fin n := ⟨r-1,by omega⟩
  have h := congrFun he t
  rw [as_columns] at h
  simp only [Pi.add_apply,fundamental,Columns.box,t,ite_eq_left (show r-1<r by omega),
    ite_eq_right (show ¬r-1<u-v by omega)] at h
  split at h <;> norm_num at h <;> linarith

private lemma signs {a b : ℕ} (hne : a%2 ≠ b%2) :
    (-1:ℝ)^(a%2) = -(-1:ℝ)^(b%2) := by
  rcases show (a%2=1 ∧ b%2=0) ∨ (a%2=0 ∧ b%2=1) by omega with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rw [ha,hb] <;> norm_num

include D H P hx

theorem coordinates [NeZero n] [NeZero d]
    (hr : r ≤ n) (hs : T.shift = 2*(N:ℝ)*V.cT)
    {root : F} (ht : wt root = fundamental n δ r + fundamental n δ r)
    (he : T.ε root = 1) :
    ∃ C : SymplecticSquare T n r, C.u root = r ∧ C.v root = 0 := by
  have : Nonempty J := ⟨(D.long 0).choose⟩
  choose u v hv hu hw hc using D.columns H hx P hr
  have hi := PowerPair.distinct H hx P (D.simple H hx)
  obtain ⟨h₁,h₂⟩ := top_label hr D.pos (hv root) (hu root) ((hc root).symm.trans ht)
  have hp (j : F) : T.ε j = (-1:ℝ)^((r-u j+v j)%2) := by
    apply along_graph (p:=fun k => T.ε k = (-1:ℝ)^((r-u k+v k)%2))
      T.preconnected (root:=root) _ _ j
    · simp [h₁,h₂,he]
    intro a b e hb
    have he' : T.pair.graph.Adj a b := by rwa [T.pair_graph]
    have hm := D.parity_step H P he' hi (hc a) (hc b)
      (hv a) (hv b) (hw a) (hw b) (hu a) (hu b)
    rw [T.edge_parity e,hb,signs hm]
  have hs' (j : F) :
      T.C j = (u j : ℝ) * (2*n+3-u j) - v j * ((v j : ℝ)+1) := by
    have h := PowerPair.eigen H P j
    change (T.C j - T.shift)/2 = _ at h
    rw [hs,hc,D.half H,rootCasimir,Columns.casimir D.norm (hv j) (hw j)] at h
    linarith
  let C : SymplecticWeights T n r :=
    ⟨u,v,hv,hu,hw,hp,hs'⟩
  refine ⟨⟨C,?_⟩,h₁,h₂⟩
  intro a b e
  exact D.distance_bound H P (by rwa [T.pair_graph]) (hc a) (hc b)

end SymplecticFrame
end Kpz.ThermalCurrent
