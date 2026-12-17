import Kpz.ThermalDefect.CutRegister
import Kpz.ThermalTransport.RowProduct

/-!
# Physical observables on the left of a cut
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

/-- Local observables supported on sites at or to the left of the origin. -/
def leftLocal (d : ℕ) [NeZero d] : Submodule ℂ (Loc d) :=
  (HL (Set.Iic 0)).comap (Loc d).subtype

/-- Closure in the norm defined by connected thermal correlations. -/
def leftSpace (G : GibbsLimit η β) : Submodule ℂ G.form.H :=
  ((leftLocal d).map G.form.embed).topologicalClosure

lemma left_closed (G : GibbsLimit η β) : IsClosed (leftSpace G : Set G.form.H) :=
  Submodule.isClosed_topologicalClosure _

lemma left_embed (G : GibbsLimit η β) {v : Loc d} (hv : (v : Hs d) ∈ HL (Set.Iic 0)) :
    G.form.embed v ∈ leftSpace G :=
  Submodule.le_topologicalClosure _ ⟨v,hv,rfl⟩

lemma left_interval {v : Loc d} (hv : (v : Hs d) ∈ HL (Set.Iic 0)) :
    ∃ r : ℕ, (v : Hs d) ∈ HL (Iv (-(r:ℤ)) (r+1)) := by
  obtain ⟨r,hr⟩ := v.2
  refine ⟨r,?_⟩
  have h := EL_mem (Iv (-(r:ℤ)) (2*r+1) ∩ Set.Iic 0) (v : Hs d)
  rw [← EL_EL_inter,EL_of_mem hv,EL_of_mem hr] at h
  refine HL_mono ?_ h
  rintro i ⟨⟨hi,_⟩,hi'⟩
  change i ≤ 0 at hi'
  exact ⟨hi,by push_cast; omega⟩

lemma left_shift {x : G.form.H} (hx : x ∈ leftSpace G) {m : ℤ} (hm : m ≤ 0) :
    G.form.T m x ∈ leftSpace G := by
  refine closure_minimal ?_ ((left_closed G).preimage (G.form.T m).continuous) hx
  rintro y ⟨v,hv,rfl⟩
  change G.form.T m (G.form.embed v) ∈ leftSpace G
  rw [G.form.T_embed]
  apply left_embed
  obtain ⟨r,hr⟩ := left_interval hv
  exact HL_mono ((Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr
    (by push_cast; omega))) (Sh_mem_HL hr m)

/-- Centering in the thermal Hilbert space excludes any nonzero
translation invariant component. A left-supported gradient therefore
has a left-supported primitive. -/
theorem left_primitive {x : G.form.H} (hx : x - G.form.T (-1) x ∈ leftSpace G) :
    x ∈ leftSpace G := by
  let E := G.equilibrium
  have hn (n : ℕ) : x - E.T (-(n:ℤ)) x ∈ leftSpace G := by
    induction n with
    | zero => simp [E.zero]
    | succ n ih =>
      have hy := left_shift hx (show -(n:ℤ) ≤ 0 by omega)
      change E.T (-(n:ℤ)) (x - E.T (-1) x) ∈ _ at hy
      rw [map_sub,E.add,← neg_add] at hy
      simpa using (leftSpace G).add_mem ih hy
  let : CompleteSpace (leftSpace G) := (left_closed G).completeSpace_coe
  rw [← (leftSpace G).orthogonal_orthogonal]
  refine (Submodule.mem_orthogonal _ x).mpr fun u hu => ?_
  apply inner_eq_zero_symm.mpr
  apply tendsto_nhds_unique _ (E.cluster x u)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have he := E.inner_T (-(n:ℤ)) x u
  rw [neg_neg] at he
  change ⟪x,u⟫_ℂ = ⟪x,E.T (n:ℤ) u⟫_ℂ
  rw [← he]
  exact sub_eq_zero.mp (by
    rw [← inner_sub_left]
    exact (Submodule.mem_orthogonal _ u).mp hu _ (hn n))

lemma left_density (G : GibbsLimit η β) (q : One d) :
    G.form.embed (spinDensity q) ∈ leftSpace G := by
  apply left_embed
  exact HL_mono ((Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr (by simp))) (qv_mem 0)

omit [Nonempty α] in
theorem left_transported {q : One d} {C : G.PhysicalCut q} {Q : Matrix α α ℂ}
    (hp : 0 < G.susceptibility q) (hc : Realizes R Q C) :
    C.transported ∈ leftSpace G := by
  refine (left_closed G).mem_of_tendsto
    (GibbsLimit.PhysicalCut.limit_transported hp hc) (Eventually.of_forall fun n => ?_)
  exact left_embed G (v:=finiteRegister R Q n) (HL_mono ((Iv_subset_Iic _ _).trans
    (Set.Iic_subset_Iic.mpr (by push_cast; omega))) (emb_mem _ _))

end HalfLine

end Kpz.ThermalPressure

