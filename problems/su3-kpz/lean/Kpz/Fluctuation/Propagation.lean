import Kpz.Fluctuation.Enlarge

/-!
# Propagating a strong limit

For a transformation realized by trace-preserving embeddings, it
suffices to prove convergence on the linear fields of intervals.
The conclusion then holds for every strongly convergent sequence.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

variable {b : ℕ → ℤ} {F : Window d L} {U : ℕ → Hs d →L[ℂ] Hs d}
  (hU : ∀ N, Realized (U N)) (hb : Located b) (hL : Sized L)

include hU hb hL in
lemma strong_exponential (hf : ∀ N, (F N)ᴴ = F N)
    (h : Strong (fun N => U N (emb (b N) (L N) (F N)))) (t : ℝ) :
    Strong (fun N => U N (emb (b N) (L N) (expI (F N) t))) := by
  refine Strong.close fun ε hε => ?_
  obtain ⟨a,R,Y,⟨p⟩,ha,hR,hY,h₁⟩ := h.enlarge hb hL (show 0 < ε/(|t|+1) by positivity)
  have hB : Basic (fun N => Kpz.TraceState.hermPart (Y N)) :=
    (hY.add hY.adj).smul (1/2)
  refine ⟨_,(hB.expI t).strong ha hR,?_⟩
  filter_upwards [h₁] with N hN
  rw [← p.place,Comparison.map_exponential]
  have he := p.hermitian N (hf N)
  refine ((hU N).on_exp _ he (Kpz.TraceState.hermPart_conjTranspose _) t).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left ((hU N).on_herm _ he _) (abs_nonneg _)).trans_lt ?_
  rw [p.place]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _)).trans_lt ((lt_div_iff₀' (by positivity)).mp hN)

def OnBlocks (U : ℕ → Hs d →L[ℂ] Hs d) : Prop :=
  ∀ {b : ℕ → ℤ} {L : ℕ → ℕ} {q : Mat (Fin d)}, Located b → Sized L → qᴴ = q → trace q = 0 →
    Strong (fun N => U N (field q b L N))

def Propagates (U : ℕ → Hs d →L[ℂ] Hs d) : Prop :=
  ∀ {X : ℕ → Hs d}, Strong X → Strong (fun N => U N (X N))

lemma trace_zero {q : Mat (Fin d)} (h : ntr q = 0) : trace q = 0 := by
  rw [ntr,Fintype.card_fin] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)))

omit [NeZero d] in
lemma wave_rescaled (h : k ≤ n) (q : Mat (Fin d)) (t : ℝ) (N : ℕ) :
    expI ((N:ℂ)⁻¹ • spinSum h q) t = wave h q (t/N) := by
  simp only [wave,expI,← Complex.coe_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_smul,
    div_eq_mul_inv]
  rw [mul_assoc (t:ℂ),mul_comm Complex.I]

include hU hb hL in
lemma OnBlocks.basic (h : OnBlocks U) (hF : Basic F) :
    Strong (fun N => U N (emb (b N) (L N) (F N))) := by
  induction hF with
  | one =>
    exact (reach_one.strong hb hL).congr (Eventually.of_forall fun N => ((hU N).on_one _ _).symm)
  | @spin M e hM q hq h₀ t =>
    have hh : Strong (fun N => U N (emb (b N) (L N) ((N:ℂ)⁻¹ • spinSum (e N) q))) :=
      (h hb hM hq (trace_zero h₀)).congr (Eventually.of_forall fun N => by
        rw [emb_smul,block_embedding,field])
    have hs (N : ℕ) : ((N:ℂ)⁻¹ • spinSum (e N) q)ᴴ = (N:ℂ)⁻¹ • spinSum (e N) q := by
      rw [conjTranspose_smul,Complex.star_def,map_inv₀,map_natCast,prefix_adj,hq]
    exact (strong_exponential hU hb hL hs hh t).congr (Eventually.of_forall fun N => by
      rw [wave_rescaled])
  | smul c _ ih =>
    exact (ih.smul c).congr (Eventually.of_forall fun N => by rw [emb_smul,map_smul])
  | add _ _ ih ik =>
    exact (ih.add ik).congr (Eventually.of_forall fun N => by rw [emb_add,map_add])
  | mul _ hz ih ik => exact strong_product hU hb hL hz ih ik
  | adj _ ih => exact strong_adjoint hU hb hL ih

include hU in
theorem OnBlocks.propagates (h : OnBlocks U) : Propagates U := by
  intro X hX
  refine Strong.close fun ε hε => ?_
  obtain ⟨a,K,Y,ha,hK,hY,h₁⟩ := hX ε hε
  refine ⟨_,h.basic hU ha hK hY,h₁.mono fun N hN => ?_⟩
  rwa [← map_sub,(hU N).iso]

lemma Propagates.compose {V : ℕ → Hs d →L[ℂ] Hs d} (h : Propagates U) (g : Propagates V) :
    Propagates (fun N => (U N).comp (V N)) := fun {_} hx => h (g hx)

end Kpz.Fluctuation
