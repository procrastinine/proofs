import Kpz.ThermalCurrent.VertexGradeFamily
import Kpz.Rows.Commute

/-!
# Row commutation for auxiliary Yangian pairs

The auxiliary interchange is needed once for each pair of distinct
widths. A continuous intertwiner suffices, even if no grading of
that product is given.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Sparse Kpz.ThermalRegister Kpz.ThermalVertex

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)}
    {τ β : ℝ} {y v : Fin N → ℝ}

variable [NeZero d] [Nonempty α] {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {B : Rep G γ}

theorem AuxiliaryPair.channels (hp : AuxiliaryPair A B)
    {R : ℝ → Gate α d} {T : ℝ → Gate γ d}
    (hc : Continuous (fun u => (R u).R)) (hc' : Continuous (fun u => (T u).R))
    (hr : ∀ u, GateAt A V u (R u).R) (ht : ∀ u, GateAt B V u (T u).R)
    (u w : ℝ) : ∀ n (X : Obs d n),
      (R u).TcU ((T w).TcU X) = (T w).TcU ((R u).TcU X) := by
  obtain ⟨L,hl,hg,hu⟩ := hp
  have h := yang_baxter hl hc hc' hg hr ht u w 0
  have ha := congrArg (rho3 α γ d) h
  simp only [sub_zero,map_mul,rho3_emb12,rho3_emb13,rho3_emb23] at ha
  let U := L (u-w)
  have hu₁ : Uᴴ * U = 1 := hu _
  have hu₂ : U * Uᴴ = 1 := mul_eq_one_comm.mp hu₁
  refine TcU_comm_of_interchange _ _ U hu₁ hu₂ ?_
  rw [← Matrix.mul_assoc _ (eA1 γ d (R u).R),ha,Matrix.mul_assoc _ _ (auxHom _ _ Uᴴ),
    ← map_mul,hu₂,map_one,Matrix.mul_one]

theorem AuxiliaryPair.rows (hp : AuxiliaryPair A B)
    {R : ℝ → Gate α d} {T : ℝ → Gate γ d}
    (hc : Continuous (fun u => (R u).R)) (hc' : Continuous (fun u => (T u).R))
    (hr : ∀ u, GateAt A V u (R u).R) (ht : ∀ u, GateAt B V u (T u).R)
    (u w : ℝ) : (R u).Trow * (T w).Trow = (T w).Trow * (R u).Trow := by
  exact Trow_comm_of_TcU _ _ (hp.channels hc hc' hr ht u w)

theorem AuxiliaryPair.graph_channels {A : Rep S.𝔤 α} {B : Rep S.𝔤 γ}
    (hp : AuxiliaryPair A B)
    (x : AbsorbingGraph S A) (z : AbsorbingGraph S B)
    (u w : ℝ) : ∀ n (Y : Obs d n),
      (x.gate u).TcU ((z.gate w).TcU Y) = (z.gate w).TcU ((x.gate u).TcU Y) :=
  hp.channels ((continuous_const (y := Complex.I)).smul x.labels.continuous_op)
    ((continuous_const (y := Complex.I)).smul z.labels.continuous_op) x.intertwines z.intertwines u w

theorem AuxiliaryPair.graph_rows {A : Rep S.𝔤 α} {B : Rep S.𝔤 γ}
    (hp : AuxiliaryPair A B)
    (x : AbsorbingGraph S A) (z : AbsorbingGraph S B)
    (u w : ℝ) : (x.gate u).Trow * (z.gate w).Trow = (z.gate w).Trow * (x.gate u).Trow :=
  Trow_comm_of_TcU _ _ (hp.graph_channels x z u w)

theorem GradedHyp.channels (hf : GradedHyp X) (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (u : ℕ → ℝ) : ∀ n (Y : Obs d n),
      ((X s hs).gate (u s)).TcU (((X t ht).gate (u t)).TcU Y) =
      ((X t ht).gate (u t)).TcU (((X s hs).gate (u s)).TcU Y) := by
  intro n Y
  rcases lt_trichotomy s t with h | rfl | h
  · exact (hf.exchange s t hs h).graph_channels (X s hs) (X t ht) _ _ n Y
  · rfl
  · exact ((hf.exchange t s ht h).graph_channels (X t ht) (X s hs) _ _ n Y).symm

theorem GradedHyp.commutes (hf : GradedHyp X) (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (u : ℕ → ℝ) :
    ((X s hs).gate (u s)).Trow * ((X t ht).gate (u t)).Trow =
      ((X t ht).gate (u t)).Trow * ((X s hs).gate (u s)).Trow := by
  exact Trow_comm_of_TcU _ _ (hf.channels s t hs ht u)

end Kpz.ThermalCurrent
