import Kpz.ThermalCorrected.EdgeOverlap
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Isolated exceptions for the corrected charge

At the trace state the susceptibility of the end spin is its one-site
variance. Analyticity makes its zero set finite on every compact
temperature interval. The argument also applies on an affine line
through any point where the susceptibility is nonzero.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic
namespace Kpz.ThermalState

variable {d n : ℕ} [NeZero d] {M β : ℝ} {η : Bond d} {q : One d}

theorem finite_zeros {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {b : ℝ} (hb : f b ≠ 0) {K : Set ℝ} (hk : IsCompact K) :
    {x ∈ K | f x = 0}.Finite := by
  have hu := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left (fun h => hb (h (Set.mem_univ b)))
  have hc : {x | f x ≠ 0} ∈ codiscreteWithin K :=
    Filter.codiscreteWithin_mono (Set.subset_univ K) hu
  exact (hk.finite_sdiff_of_mem_codiscreteWithin hc).subset fun x hx =>
    ⟨hx.1,fun h => h hx.2⟩

/-- A commutator with any conserved spin has zero one-point function
even at a boundary. -/
theorem zeroSpin_commutator {p v : One d} (hp : η.Conserves p)
    (hx : adM p v = Complex.I • q) (β : ℝ) : ZeroSpin η β q := by
  intro n i
  have h := gibbs_loc_ad 0 i β p v hp
  rw [hx, loc_smul, gibbs_smul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

omit [NeZero d] in
theorem trace_commutator {p v : One d} (hx : adM p v = Complex.I • q) : trace q = 0 := by
  have h := congrArg Matrix.trace hx
  rw [ad_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul,
    smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero

theorem edgeResponse_trace (η : Bond d) (ht : trace q = 0) :
    edgeResponse η 0 q = (ntr (q*q)).re := by
  have he (n : ℕ) : edgeProbe η 0 q n = ntr (q*q) := by
    rw [edgeProbe, edgeMatrix_value, trace_loc_sum _ ht, ite_eq_left (mem_univ _)]
  simp only [edgeResponse, he]
  exact tendsto_const_nhds.limUnder_eq

theorem edgeResponse_trace_pos (η : Bond d) (ht : trace q = 0) (hq : qᴴ = q) (hv : q ≠ 0) :
    0 < edgeResponse η 0 q := by
  have hp := re_ntr_conjTranspose_mul_self_pos _ hv
  rw [hq] at hp
  rw [edgeResponse_trace η ht]
  exact hp

theorem affineBond_gibbs (η : Bond d) (x : ℝ) (n : ℕ) (A : Obs d n) :
    gibbs ((affineBond η η x).HZ 0 n) 1 A = gibbs (η.HZ 0 n) (1+x) A := by
  have h : (affineBond η η x).HZ 0 n = (1+x) • η.HZ 0 n := by
    rw [affineBond_HZ, Complex.coe_smul, add_smul, one_smul]
  simp only [gibbs,partition,h,weight,one_smul,smul_neg]

theorem edgeResponse_beta (η : Bond d) (hq : qᴴ = q) (hz : ∀ β : ℝ, ZeroSpin η β q) :
    AnalyticOnNhd ℝ (fun β => edgeResponse η β q) Set.univ := by
  have hs (x : ℝ) : ZeroSpin (affineBond η η x) 1 q := by
    intro n i
    rw [affineBond_gibbs, hz]
  intro b _
  have ha := edgeResponse_analytic η η hq hs (b-1) (Set.mem_univ _)
  have h : AnalyticAt ℝ (fun x : ℝ => x-1) b := analyticAt_id.sub analyticAt_const
  refine (ha.comp (f:=fun x : ℝ => x-1) h).congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, edgeResponse, edgeProbe, affineBond_gibbs,
    add_comm (1:ℝ) (x-1), sub_add_cancel]

theorem edgeResponse_exceptions (hq : qᴴ = q) (hv : q ≠ 0) {p v : One d}
    (hp : η.Conserves p) (hx : adM p v = Complex.I • q)
    {K : Set ℝ} (hk : IsCompact K) : {β ∈ K | edgeResponse η β q = 0}.Finite :=
  finite_zeros (edgeResponse_beta η hq (zeroSpin_commutator hp hx))
    (edgeResponse_trace_pos η (trace_commutator hx) hq hv).ne' hk

/-- For any corrected charge with the indicated endpoint commutator,
the overlap and its exceptional temperatures are determined by the
one-site spin. No irreducibility or Serre relation is required here. -/
theorem corrected_coupling (hq : qᴴ = q) (hv : q ≠ 0) {p v : One d}
    (hp : η.Conserves p) (hx : adM p v = Complex.I • q)
    {κ : ℝ} (hκ : κ ≠ 0) (Y : ∀ n, Obs d (n+1))
    (he : ∀ᶠ n in atTop, spinDeriv (η.HZ 0 (n+1)) (Y n) =
      (κ:ℂ) • (loc 0 q - loc (Fin.last n) q)) :
    let L := fun β => κ * edgeResponse η β q
    (∀ β : ℝ, Tendsto (fun m => overlap (η.HZ 0 (2*m+1)) (left (centralCut m) q)
      (Y (2*m)) β) atTop (𝓝 (L β : ℂ))) ∧
    AnalyticOnNhd ℝ L Set.univ ∧ L 0 ≠ 0 ∧
    ∀ K : Set ℝ, IsCompact K → {β ∈ K | L β = 0}.Finite := by
  have ha := edgeResponse_beta η hq (zeroSpin_commutator hp hx)
  have hf : AnalyticOnNhd ℝ (fun β => κ * edgeResponse η β q) Set.univ :=
    fun b hb => analyticAt_const.mul (ha b hb)
  have hn := mul_ne_zero hκ (edgeResponse_trace_pos η (trace_commutator hx) hq hv).ne'
  refine ⟨?_,hf,hn,fun _ h => finite_zeros hf hn h⟩
  intro β
  rw [Complex.ofReal_mul]
  exact corrected_overlap hq (zeroSpin_commutator hp hx β)
    (fun n => η.HZ 0 (n+1)) Y (Eventually.of_forall fun _ => Commute.refl _) he


end Kpz.ThermalState
