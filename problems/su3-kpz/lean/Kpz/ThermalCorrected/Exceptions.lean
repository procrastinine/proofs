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

variable {d m n : ℕ} [NeZero d] {M β : ℝ} {η : Bond d} {q : One d} {W : ∀ n, Obs d (n+1)}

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

lemma gibbs_infinite (H A : Obs d n) : gibbs H 0 A = ntr A := by
  rw [gibbs_zero_beta,ntr,div_eq_inv_mul]

theorem edgeResponse_trace (η : Bond d) {τ : ℝ} (h : ∀ n, m ≤ n → ntr (W n * ∑ i : Fin (n+1), loc i q) = τ) :
    edgeResponse η 0 W q = τ := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [edgeProbe,edgeMatrix_value,gibbs_infinite,h n hn,Complex.ofReal_re]

lemma scaled_trace (κ : ℝ) (ht : trace q = 0) (hq : qᴴ = q) (n : ℕ) :
    ntr ((κ:ℂ) • loc (0 : Fin (n+1)) q * ∑ i : Fin (n+1), loc i q) = ((κ*(ntr (q*q)).re : ℝ):ℂ) := by
  have h : (starRingEnd ℂ) (ntr (q*q)) = ntr (q*q) := by
    have h := ntr_conjTranspose (q*q)
    rw [conjTranspose_mul,hq] at h
    exact h.symm
  rw [Matrix.smul_mul,ntr_smul,← gibbs_infinite (0 : Obs d (n+1)),trace_loc_sum _ ht,ite_eq_left (mem_univ _),Complex.ofReal_mul,Complex.conj_eq_iff_re.mp h]

omit [NeZero d] in
lemma spin_trace_pos (hq : qᴴ = q) (hv : q ≠ 0) : 0 < (ntr (q*q)).re := by
  have hp := re_ntr_conjTranspose_mul_self_pos _ hv
  rwa [hq] at hp

theorem affineBond_gibbs (η : Bond d) (x : ℝ) (n : ℕ) (A : Obs d n) :
    gibbs ((affineBond η η x).HZ 0 n) 1 A = gibbs (η.HZ 0 n) (1+x) A := by
  have h : (affineBond η η x).HZ 0 n = (1+x) • η.HZ 0 n := by
    rw [affineBond_HZ, Complex.coe_smul, add_smul, one_smul]
  simp only [gibbs,partition,h,weight,one_smul,smul_neg]

theorem edgeResponse_beta (η : Bond d) (hw : FirstSites W m) (hz : ∀ β : ℝ, ZeroSpin η β q) :
    AnalyticOnNhd ℝ (fun β => edgeResponse η β W q) Set.univ := by
  have hs (x : ℝ) : ZeroSpin (affineBond η η x) 1 q := by
    intro n i
    rw [affineBond_gibbs, hz]
  intro b _
  have ha := edgeResponse_analytic η η hw hs (b-1) (Set.mem_univ _)
  have h : AnalyticAt ℝ (fun x : ℝ => x-1) b := analyticAt_id.sub analyticAt_const
  refine (ha.comp (f:=fun x : ℝ => x-1) h).congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, edgeResponse, edgeProbe, affineBond_gibbs,
    add_comm (1:ℝ) (x-1), sub_add_cancel]

theorem edgeResponse_exceptions (hw : FirstSites W m) (hz : ∀ β : ℝ, ZeroSpin η β q) {τ : ℝ} (hτ : τ ≠ 0)
    (h : ∀ n, m ≤ n → ntr (W n * ∑ i : Fin (n+1), loc i q) = τ)
    {K : Set ℝ} (hk : IsCompact K) : {β ∈ K | edgeResponse η β W q = 0}.Finite :=
  finite_zeros (edgeResponse_beta η hw hz) (by rwa [edgeResponse_trace η h]) hk

/-- The same operator on the last site of every chain. -/
lemma LastSites.scaled (c : ℂ) (q : One d) : LastSites (fun n => c • loc (Fin.last n) q) 0 (‖c‖*‖q‖) where
  after n _ := by
    have h : After (n-0) (loc (Fin.last n) q) := by simpa using loc_after (Fin.last n) q
    exact h.smul c
  bound n _ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_loc_op_le _ _) (norm_nonneg _)

/-- For any corrected charge with the indicated endpoint commutator,
the overlap and its exceptional temperatures are determined by the
one-site spin. No irreducibility or Serre relation is required here. -/
theorem corrected_coupling (hq : qᴴ = q) (hv : q ≠ 0) {p v : One d}
    (hp : η.Conserves p) (hx : adM p v = Complex.I • q)
    {κ : ℝ} (hκ : κ ≠ 0) (Y : ∀ n, Obs d (n+1))
    (he : ∀ᶠ n in atTop, spinDeriv (η.HZ 0 (n+1)) (Y n) =
      (κ:ℂ) • (loc 0 q - loc (Fin.last n) q)) :
    let L := fun β => edgeResponse η β (fun n => (κ:ℂ) • loc (0 : Fin (n+1)) q) q
    (∀ β : ℝ, Tendsto (fun m => overlap (η.HZ 0 (2*m+1)) (left (centralCut m) q)
      (Y (2*m)) β) atTop (𝓝 (L β : ℂ))) ∧
    AnalyticOnNhd ℝ L Set.univ ∧ L 0 ≠ 0 ∧
    ∀ K : Set ℝ, IsCompact K → {β ∈ K | L β = 0}.Finite := by
  have hz := zeroSpin_commutator hp hx
  have hw := FirstTerm.scaled (d:=d) κ hq
  have ht (n : ℕ) (_ : 0 ≤ n) := scaled_trace κ (trace_commutator hx) hq n
  have hn : κ*(ntr (q*q)).re ≠ 0 := mul_ne_zero hκ (spin_trace_pos hq hv).ne'
  refine ⟨fun β => ?_,edgeResponse_beta η hw.toFirstSites hz,by
    dsimp only
    rwa [edgeResponse_trace η ht],fun _ h => edgeResponse_exceptions hw.toFirstSites hz hn ht h⟩
  exact corrected_overlap hq (hz β) hw (LastSites.scaled (κ:ℂ) q)
    (fun n => η.HZ 0 (n+1)) Y (Eventually.of_forall fun _ => Commute.refl _) (he.mono fun n h => by rw [h,smul_sub])

end Kpz.ThermalState
