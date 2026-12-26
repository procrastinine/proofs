import Kpz.ThermalCurrent.VertexRayPower
import Kpz.ThermalRegister.AdjointRay
import Kpz.ThermalRegister.EdgeAbsorption

/-!
# Graded auxiliary family for a physical power

Each auxiliary width uses the full rectangle of allowed physical
weights, with split-Casimir differences estimated only at transitions
of the spin operator. Several constituents at a single level are
therefore allowed.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

variable {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}
    {C σ : ℝ} {y : Fin N → ℝ}

open Kpz.ThermalRegister.Casimir Branching

namespace PowerRay

variable {p : ℕ}

private theorem graded (h : PowerRay U ω ρ p) [Nonempty J] [NeZero d]
    (q : Cover U.rootWeight ω Γ false) (q₀ : Cover U.rootWeight ω Γ₀ true)
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  obtain ⟨j,hj,_⟩ := h.long
  obtain ⟨i,_⟩ := q.step j hj
  have : Nonempty I := ⟨i⟩
  have H := SiteBase.of_covers h.frame h.highest h.grades q q₀
  obtain ⟨f,gaps,ha⟩ := adjoint_realizations (S:=S) h.frame h.full h.grades h.long
  have hx := direction_act U S.cV_pos.ne' ω
  have r := grading_roots (S:=S) h.frame h.full H.ray h.grades H.pairing
    (fun k => ⟨q.index k,q.root k⟩)
  have hb := adjointRep_isAdjoint S
  let Z := (adjointRep S).act (direction U ω)
  have hz : Z*Z*Z=Z := by
    dsimp only [Z]
    rw [adjoint_act hb]
    exact grade_cubic S.cV_pos.ne' hx h.grades
  obtain ⟨T,inst,μ,hl,hm,ho⟩ := Extreme.support S.cV_pos.ne' hx hz h.grades
  have hp := SameRay.positive Γ ω ρ p
  obtain ⟨C,T₀,hC,habs⟩ := edge_absorption S _ r (2*SameRay.radius Γ ω ρ p) (SameRay.width I p)
    (by positivity) (by positivity) H.dual_positive hm ho hb hz (direction_pair h.frame h.full hx hx)
  refine H.graded_of_members (m:=SameRay.width I p) hp hC gaps ?_ hy ht hσ
  filter_upwards [gaps.positive,gaps.tendsto.eventually (eventually_ge_atTop p),ha,
    gaps.tendsto.eventually (angle_range T₀ 18)] with s hs hp' hh hab
  obtain ⟨n,nn,A,R,hg,X,hX⟩ := hh
  have g := H.make_aux q q₀ h.grades hs hg hX
  have hr : PowerRestriction A (adjointRep S) (direction U ω) (f s) Γ
      (gradeRoots U.rootWeight ω 0) ω ρ (gradeHalf U.rootWeight ω) μ :=
    ⟨highest_line (H.auxiliary g hs).positive.ne' (hg.act_linear S.cV_pos.ne' hx) hX,
     levi_branch_of_table (H.auxiliary g hs) (H.same g hs) h.full
       (hg.act_linear S.cV_pos.ne' hx) h.grades hb g.weights,
     H.adjoint_product g hs hb hl⟩
  obtain ⟨Sec⟩ := H.register g hs
  obtain ⟨F,inst,P,root,z,lab,⟨D⟩⟩ := SameRay.chart H h.grades q g hs hp'
  have hf : (f s:ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hs).ne'
  let M : AbsorbingGraph S A :=
    { Sec := Sec, J := F, P := P, root := root, z := z, labels := lab
      M := C*(f s:ℝ)^2*Real.log (2*f s)
      absorption := (habs _ 0 hab lab Sec (H.columns g hs).casimir hr
        ⟨D.edge,by exact_mod_cast D.card⟩ (H.dual g hs Sec)).left.mono
          (by rw [angle_zero hf,one_pow,div_one]) }
  exact ⟨{ dim := n, A := A, R := R, aux := g, X := M, physical := ⟨D⟩, time := le_rfl }⟩

/-- A positive power on a cominuscule ray needs no assumed table of
tensor products or auxiliary sectors, even when some grades contain
several constituents. -/
theorem automatic [NeZero d] (h : PowerRay U ω ρ p)
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  have : Nonempty J := ⟨h.long.choose⟩
  obtain ⟨I,inst,Γ,⟨q⟩⟩ := Branching.cover h.frame h.grades h.long false
  obtain ⟨I₀,inst₀,Γ₀,⟨q₀⟩⟩ := Branching.cover h.frame h.grades h.long true
  exact h.graded q q₀ hy ht hσ

end PowerRay
end Kpz.ThermalCurrent
