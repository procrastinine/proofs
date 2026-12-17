import Kpz.ModeExclusion.GaugeArcEntry

/-!
# An arc criterion for finite tests

A fixed rearrangement identifies the endpoint tests with correlations
in one classical ensemble. The same ensemble bounds each intermediate
relative rotation, even though those estimates can use different row
separations and lattice scales for each mesh.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Kpz.LaxFamily Set Filter Topology
open scoped ComplexConjugate ProbabilityTheory Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype γ]
  {l : ι → RowLabel} {L M : List ι} {N R K U s x ε : ℝ}
  {V T : (ι → Plane (Fin d)) → ι → Plane (Fin d)}
  {A : Observation α l R K L} {B : Observation β l R K M} {C : Cuts γ L M}

namespace Tests
variable (W : Tests d A B C)
  (J : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i)) (a : ι → Fin (d-1))

def OnArc (h x y D ε : ℝ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ U : ℝ, ∃ᶠ N : ℝ in atTop,
    OnMesh h p (fun s => Geometry (fun i => moved (l i) s) U N) ∧
    (∀ k, |cost J a C l W.f W.g 0 N k - x| ≤ ε) ∧
    (∀ k, |cost J a C l W.f W.g h N k - y| ≤ ε) ∧
    ∃ E : Fin (p+1) → ℝ,
      (∑ i, E i) ≤ D * R^2 * (p+1:ℝ) ∧
      ∀ i k, cost J a C l W.r W.r (node h p i) N k ≤ E i

def arcRate (S : Kpz.LaxFamily.Setting n d) (K D : ℝ) :=
  budget (averageTrace S) K 1 1 1 K K + ‖averageTrace S‖ * (2*S.V.cT*n*(D+1))

variable {J W a} {h y D : ℝ}

omit [∀ i, IsMarkovKernel (κ i)] in
lemma OnArc.separated (g : W.OnArc J a h x y D ε) : Separated l L := by
  obtain ⟨p,U,hp⟩ := g.exists
  obtain ⟨N,hN⟩ := hp.exists
  have hd : ∀ r : RowLabel, moved r 0 = r := by
    rintro ⟨u,v,hv⟩
    simp [moved,divisor]
  simpa only [hd] using hN.1.1.separated A.cut.nodup

set_option maxHeartbeats 650000 in
theorem OnArc.increment [Nonempty α] [Nonempty β] (g : W.OnArc J a h x y D ε)
    (hp : L.Perm M) (hr : 1 ≤ R) (hk : 0 ≤ K) (he : 0 < ε)
    (hh : h ∈ Icc (0:ℝ) 1) : |y-x| ≤ arcRate S K D * R * h + 4*ε := by
  let ν := planeLaws d (Cell.height ∘ a)
  have hν := planeLaws_invariant d (Cell.height ∘ a)
  obtain ⟨T,ht,hT,hm,_⟩ := permute_exists ν hν hp g.separated
  let X := wordSlice hν (MeasurePreserving.id (Measure.pi ν)) continuous_id A.cut A.size
  let Y := wordSlice hν hm hT B.cut B.size
  let f := correlation A B ν T (averageTrace S) A.cosine B.cosine
  have hz : ∃ᶠ p : ℕ in atTop, |f 0 - x| ≤ 2*ε ∧ |f h - y| ≤ 2*ε ∧
      (∑ k, rotationError A B ν T (node h p k)) ≤ 2*S.V.cT*n*(D+1)*R^2*(p+1:ℝ) := by
    apply g.mono
    rintro p ⟨U,hU⟩
    have hu (k : Fin n) := (expense_limit (S:=S) (C:=C) W.f W.g k U).eventually
      (gt_mem_nhds he)
    have hv (k : Fin n) := (expense_limit (S:=S) (C:=C) W.r W.r k U).eventually
      (gt_mem_nhds zero_lt_one)
    obtain ⟨N,⟨hN,hx,hy,E,hE,hb⟩,hf,hg⟩ := (hU.and_eventually
      ((eventually_all.mpr hu).and (eventually_all.mpr hv))).exists
    refine ⟨W.arc_value J a ht hN.1 (fun k => ?_),W.arc_value J a ht hN.2.1
      (fun k => ?_),?_⟩
    · rw [two_mul]; exact add_le_add (hx k) (hf k).le
    · rw [two_mul]; exact add_le_add (hy k) (hf k).le
    have hv (i : Fin (p+1)) := W.arc_rotation J a ht (hN.2.2 i)
      (fun k => add_le_add (hb i k) (hg k).le)
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv i)).trans
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,mul_one]
    have hc := S.cV_pos
    rw [show 2*S.V.cT*n*(D+1)*R^2*(p+1:ℝ) = 2*S.V.cT*(n*((D+1)*R^2*(p+1:ℝ))) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ R^2-1 by nlinarith) (show 0 ≤ (p:ℝ)+1 by positivity)]
  obtain ⟨_,h₁,h₂,_⟩ := hz.exists
  have hx : |f h - f 0| ≤ arcRate S K D * R * h :=
    arc_signal X Y hr hk (averageTrace_cyclic S) A.re_le B.re_le hh
      (D:=2*S.V.cT*n*(D+1)) (hz.mono fun _ hb => hb.2.2)
  rw [abs_le] at h₁ h₂ hx ⊢
  constructor <;> linarith

end Tests
end Kpz.Profile.Gauge
