import Kpz.Profile.WaveExchangeFamilies
import Kpz.Profile.ScatterPairCrossing

/-!
# Product eigenvalues for the rectangular exchange
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace RectangleModule
open Kpz.Profile.Scatter.Chain

variable [NeZero d] (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)
  {v : ι × ι → ℂ} {L : List ℝ} {n : ℕ}

abbrev exchangePath (x : ℝ) := R.stripMatrix ha₀ ha x

lemma chain_total (i j : Fin d) (hv : v ∈ space (R.exchangePath ha₀ ha) L) :
    R.pairZ i j *ᵥ v ∈ space (R.exchangePath ha₀ ha) L :=
  stable (fun x hx => (R.strip_spec ha₀ ha (t := x) hx).total i j) v hv

lemma chain_relative (i j : Fin d) (hl : L.length ≤ n) (hg : ∀ z ∈ L, 1 ≤ |z|)
    (hv : v ∈ space (R.exchangePath ha₀ ha) L) :
    R.pairY i j *ᵥ v ∈ stage (R.exchangePath ha₀ ha) (n+1) := by
  let V := R.exchangePath ha₀ ha
  let D (x : ℝ) := auxHom (ι × ι) (Fin d) (V x)
  let W := (stage V (n+1)).comap ((siteComponent i).comp R.relativeSpin.mulVecLin)
  have he (x : ℝ) (hx : |x| < 1) : Commute (D x) R.totalSpin := by
    unfold D V exchangePath
    rw [R.stripMatrix_eq ha₀ ha (t := x) hx]
    exact R.exchange_commutes ha₀ ha hx
  have hs : space D L ≤ W := by
    apply invariant_test (R.total_hermitian ha.le) (stable he)
    intro w hw hw₀ z hz
    have hZ := R.total_gap ha₀ ha _ hw₀ z hz
    change siteComponent i (R.relativeSpin *ᵥ w) ∈ stage V (n+1)
    refine Submodule.subset_span ⟨z::L, by simpa, by simpa [hZ] using hg,?_⟩
    intro x hx
    have ht : RelativeTransport (D x) R.totalSpin R.relativeSpin x := by
      unfold D V exchangePath
      rw [R.stripMatrix_eq ha₀ ha (t := x) hx]
      exact R.exchange_transport ha₀ ha hx
    have hh := ht.eigenvalue (R.anticommutation ha.le) hx hZ (space_mem hw x hx) hz
    rw [← component_aux,show auxHom (ι × ι) (Fin d) (V x) = D x by rfl,hh,
      map_smul,value_cons]
  rw [← component_column]
  apply hs
  intro x hx
  rw [show D x = auxHom (ι × ι) (Fin d) (R.exchangePath ha₀ ha x) by rfl,
    pairVector_aux,space_mem hv x hx]
  exact (tensorLeft _).map_smul _ _

lemma chain_step (i j : Fin d) (hv : v ∈ stage (R.exchangePath ha₀ ha) n) :
    R.pairA i j *ᵥ v ∈ stage (R.exchangePath ha₀ ha) (n+1) ∧
    R.pairB i j *ᵥ v ∈ stage (R.exchangePath ha₀ ha) (n+1) := by
  let W := stage (R.exchangePath ha₀ ha) (n+1)
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨L,hl,hg,he⟩ := hv
    have ht : R.pairZ i j *ᵥ v ∈ W := Submodule.subset_span
      ⟨L,hl.trans (Nat.le_succ _),hg,R.chain_total ha₀ ha i j he⟩
    have hd := R.chain_relative ha₀ ha i j hl hg he
    have h₁ := W.smul_mem (1/2:ℂ) (W.add_mem ht hd)
    have h₂ := W.smul_mem (1/2:ℂ) (W.sub_mem ht hd)
    simp only [pairZ,pairY,Matrix.add_apply,Matrix.sub_apply,add_mulVec,sub_mulVec] at h₁ h₂
    rw [show ∀ x y : ι × ι → ℂ, (1/2:ℂ) • (x+y+(x-y)) = x by intros; module] at h₁
    rw [show ∀ x y : ι × ι → ℂ, (1/2:ℂ) • (x+y-(x-y)) = y by intros; module] at h₂
    exact ⟨h₁,h₂⟩
  | zero => simp only [mulVec_zero]; exact ⟨W.zero_mem,W.zero_mem⟩
  | add p q _ _ hp hq =>
    rw [mulVec_add,mulVec_add]
    exact ⟨W.add_mem hp.1 hq.1,W.add_mem hp.2 hq.2⟩
  | smul c p _ hp =>
    rw [mulVec_smul,mulVec_smul]
    exact ⟨W.smul_mem c hp.1,W.smul_mem c hp.2⟩

lemma chain_pair (L M : List (Transfer d a)) :
    pairVector (R.create L) (R.create M) ∈ stage (R.exchangePath ha₀ ha) (L.length+M.length) := by
  induction L with
  | nil =>
    rw [R.create_nil,List.length_nil,zero_add]
    induction M with
    | nil =>
      rw [R.create_nil,List.length_nil]
      refine Submodule.subset_span ⟨[],le_rfl,by simp,?_⟩
      intro x hx
      simpa [Chain.value,exchangePath,pairTop] using (R.strip_spec ha₀ ha (t := x) hx).highest
    | cons p M ih =>
      rw [R.create_cons,← pairVector_site,← R.centered_step,List.length_cons]
      exact (R.chain_step ha₀ ha p.src p.dst ih).2
  | cons p L ih =>
    rw [R.create_cons,← pairVector_aux,← R.centered_step,List.length_cons,Nat.add_right_comm]
    exact (R.chain_step ha₀ ha p.src p.dst ih).1

theorem chain_full (v : ι × ι → ℂ) :
    v ∈ stage (R.exchangePath ha₀ ha) (2*(d*s)) := by
  let K := stage (R.exchangePath ha₀ ha) (2*(d*s))
  refine product_basis_full (K := K) ?_ v
  intro u w
  have hl : R.creations ≤ K.comap (tensorLeft w) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L,rfl⟩
    have hr : R.creations ≤ K.comap (tensorRight (R.create L)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨M,rfl⟩
      change pairVector (R.create L) (R.create M) ∈ K
      by_cases hL : R.create L = 0
      · change tensorLeft _ (R.create L) ∈ K
        rw [hL,map_zero]; exact K.zero_mem
      by_cases hM : R.create M = 0
      · change tensorRight _ (R.create M) ∈ K
        rw [hM,map_zero]; exact K.zero_mem
      have hlen : L.length + M.length ≤ 2*(d*s) := by
        rw [two_mul]
        exact Nat.add_le_add (R.length_bound ha.le hL) (R.length_bound ha.le hM)
      exact stage_mono _ hlen (R.chain_pair ha₀ ha L M)
    exact hr (R.mem_creations w)
  exact hl (R.mem_creations u)

end RectangleModule


end Kpz.Profile.Scatter
