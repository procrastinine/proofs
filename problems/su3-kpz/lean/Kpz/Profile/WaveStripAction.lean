import Kpz.Profile.WaveStripRows
import Kpz.Profile.WaveStripPair
import Kpz.Profile.WaveUnitary
import Kpz.Profile.WaveTime
import Kpz.Profile.ScatterLocalKernel

/-!
# Oppositely shifted rows on a normalized charge

The adjoint kernel of each local test vector and the charge kernel
give L² continuations of both factors in the tracial pairing. At
conjugate arguments, their product on the charge law has unit
modulus. Surjectivity of the spectral transform realizes this product
as a vector, identified by all local test vectors.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}

def adjointRectangularKernel (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
    (i : RowIndex d) (x : Hs d) (hx : x ∈ Loc d) :
    StripKernel (fun u v => ⟪(rectangularRows S hS i u).adjoint x,
      (rectangularRows S hS i v).adjoint x⟫_ℂ) :=
  (localRectangularKernel S hS i x hx).adjoint
    (T := rectangularRows S hS i)
    (fun u v => (rectangular_rows_unitary hS i v).2.2 i u)

namespace JointRows

variable {J : JointRows hS q Q κ}
namespace Continuation

variable (A : J.Continuation)

def pair (p : ℝ × Ω) (i : RowIndex d) (z : ℂ) :=
  A.F p i z * A.F p i (conj z)

lemma measurable_pair (i : RowIndex d) (z : ℂ) : Measurable fun p => A.pair p i z :=
  (A.measurable.comp (measurable_id.prodMk (measurable_const (a := (i,z))))).mul
    (A.measurable.comp (measurable_id.prodMk (measurable_const (a := (i,conj z)))))

lemma pair_unit (p : ℝ × Ω) (i : RowIndex d) {z : ℂ} (hz : z ∈ strip) :
    ‖A.pair p i z‖ = 1 := by
  have h := congrArg norm ((A.phase i p).reflection z hz)
  rw [norm_mul,RCLike.norm_conj,norm_one] at h
  rw [pair,norm_mul]
  exact h

theorem adjoint_agree (i : RowIndex d) (x : Hs d) (u : ℝ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ,
      J.spectrum.coefficient ((rectangularRows S hS i u).adjoint x) p =
        conj (A.F p i u) * J.spectrum.coefficient x p := by
  have hg := (J.diagonal i u).adjoint (J.reducing i u) (rectangular_unitary hS i u)
    (fun p => J.unit p i u)
  have hr (v) (hv : v ∈ J.spectrum.space) :
      (rectangularRows S hS i u).adjoint.adjoint v ∈ J.spectrum.space := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact (J.diagonal i u).stable v hv
  filter_upwards [hg.projected hr x,A.agree i u] with p hp h
  rw [hp,h]

theorem pair_kernel (i : RowIndex d) {x : Hs d} (hx : x ∈ Loc d)
    (K : StripKernel (fun u v => ⟪x,rectangularRows S hS i v
      (rectangularRows S hS i u (ev q))⟫_ℂ)) {z : ℂ} (hz : z ∈ strip)
    {Y : J.spectrum.space}
    (hy : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.transform Y p = A.pair p i z) :
    K.K z (conj z) = ⟪x,Y.val⟫_ℂ := by
  obtain ⟨V⟩ := (adjointRectangularKernel S hS i x hx).extend J.spectrum.coefficient
  have he (u v : ℝ) : ⟪x,rectangularRows S hS i v
      (rectangularRows S hS i u (ev q))⟫_ℂ = ⟪V.value v,(A.row i).value u⟫_ℂ := by
    rw [V.real _ (strip_real _),(A.row i).real _ (strip_real _)]
    have hm : rectangularRows S hS i u (ev q) ∈ J.spectrum.space := by
      rw [J.normalized]
      exact (J.diagonal i u).stable _ J.spectrum.charge
    rw [J.spectrum.inner_coefficient _ hm,ContinuousLinearMap.adjoint_inner_left]
  have hh := K.pair (A.row i).analytic V.analytic he z hz _ (strip_conj hz)
  rw [starRingEnd_self_apply] at hh
  have hp := (A.row i).pair_inner V hz (J.spectrum.coefficient x)
    (J.spectrum.transform Y) (fun p => (A.phase i p).analytic)
    (fun r => A.adjoint_agree i x r) hy
  rw [hh,hp,← J.spectrum.coefficient_of_mem Y.2,J.spectrum.inner_coefficient _ Y.2]

theorem pair_value [IsMarkovKernel κ] (hJ : J.Physical)
    (i : RowIndex d) {z : ℂ} (hz : z ∈ strip)
    (y : Hs d) (h : ∀ x ∈ Loc d,
      ∃ K : StripKernel (fun u v => ⟪x,rectangularRows S hS i v
        (rectangularRows S hS i u (ev q))⟫_ℂ),
        K.K z (conj z) = ⟪x,y⟫_ℂ) :
    y ∈ J.spectrum.space ∧
      ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient y p = A.pair p i z := by
  have hi : MemLp (fun p => A.pair p i z) 2 (brillouin ⊗ₘ κ) :=
    MemLp.of_bound (A.measurable_pair i z).aestronglyMeasurable 1
      (ae_of_all _ fun p => (A.pair_unit p i hz).le)
  obtain ⟨Y,hY⟩ := hJ.surjective (hi.toLp _)
  have hy : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.transform Y p = A.pair p i z := by
    rw [hY]
    exact hi.coeFn_toLp
  have he : EqOn (fun x => ⟪x,y⟫_ℂ) (fun x => ⟪x,Y.val⟫_ℂ) (Loc d : Set (Hs d)) := by
    intro x hx
    obtain ⟨K,hK⟩ := h x hx
    exact hK.symm.trans (A.pair_kernel i hx K hz hy)
  have h' : y = Y.val := ext_inner_left ℂ fun x =>
    he.closure (by fun_prop) (by fun_prop) (dense_Loc x)
  rw [h',J.spectrum.coefficient_of_mem Y.2]
  exact ⟨Y.2,hy⟩

end Continuation
end JointRows
end Kpz.Profile.Cut
