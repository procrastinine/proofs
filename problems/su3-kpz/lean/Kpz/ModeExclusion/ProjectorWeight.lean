import Kpz.ModeExclusion.ProjectorBlock
import Kpz.ModeExclusion.ProjectorEmbedding

/-!
# A common finite set of outcomes for every sufficiently long chain

The outcome projectors on the isolated block determine all the joint
weights in the thermodynamic limit. The proof works at fixed block
size and needs no bound on the time lag.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.Experiment Kpz.ModeExclusion.Microscopic.Interval


def shortSpin (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) : Matrix (Cfg d (N^2)) (Cfg d (N^2)) ℂ :=
  (N:ℂ)⁻¹ • charge q

omit [NeZero d] in
lemma shortSpin_herm (hh : qᴴ = q) (N : ℕ) :
    (shortSpin q N).IsHermitian := by
  rw [Matrix.IsHermitian,shortSpin,conjTranspose_smul,star_charge hh,star_inv₀,star_natCast]

def spinValues (hh : qᴴ = q) (N : ℕ) := outcomeValues (shortSpin_herm hh N)

def blockSpectral (hh : qᴴ = q) (N i : ℕ) (x : ℝ) :=
  emb (↑(i*N^2):ℤ) (N^2) (outcomeProj (shortSpin_herm hh N) x)

/-- Joint probability of the two outcomes from infinite-chain dynamics. -/
def bulkWeight (hh : qᴴ = q) (N t i j : ℕ) (x y : ℝ) :=
  (⟪blockSpectral hh N j x,forward (blockSpectral hh N i y) N t⟫_ℂ).re

variable {b : ℕ → ℤ} {L : ℕ → ℕ}

lemma measuredSpin_spectral (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N i : ℕ) :
    ∀ᶠ z in atTop, outcomeValues (measuredSpin_herm hh N i (b z) (L z)) = spinValues hh N ∧
      ∀ x : ℝ, emb (b z) (L z) (outcomeProj (measuredSpin_herm hh N i (b z) (L z)) x) =
        blockSpectral hh N i x := by
  filter_upwards [hframe (i*N^2+N^2)] with z hz
  let o := ((↑(i*N^2):ℤ)-b z).toNat
  have he : b z + (o:ℤ) = ↑(i*N^2) := by unfold o; omega
  have ho : o + N^2 ≤ L z := by omega
  let φ := (padStar (d:=d) ho (b z)).toAlgHom
  have hp : φ (shortSpin q N) = measuredSpin q N i (b z) (L z) := by
    rw [shortSpin,map_smul]
    rfl
  have hinj : Function.Injective φ := by
    intro X Y h
    have hg := congrArg (emb (b z) (L z)) h
    change emb (b z) (L z) (padL d (b z) (L z) o (N^2) X) =
      emb (b z) (L z) (padL d (b z) (L z) o (N^2) Y) at hg
    rw [emb_padL ho,emb_padL ho] at hg
    have hZ := congrArg (toMat (b z+o) (N^2)) hg
    rw [toMat_emb,toMat_emb] at hZ
    exact hZ
  refine ⟨outcomeValues_map (shortSpin_herm hh N) φ _ hp hinj,?_⟩
  intro x
  rw [outcomeProj_map (shortSpin_herm hh N) φ _ hp]
  change emb (b z) (L z) (padL d (b z) (L z) o (N^2) _) = _
  rw [emb_padL ho,he,blockSpectral]

lemma spinOutcomes_weighted (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) (f : ℝ × ℝ → ℝ) :
    Tendsto (fun z => ∫ x, f x ∂spinOutcomes hh N t i j (b z) (L z)) atTop
      (𝓝 (∑ x ∈ spinValues hh N, ∑ y ∈ spinValues hh N,
        bulkWeight hh N t i j x y * f (x,y))) := by
  let T := (N:ℝ)^3*t
  have h (x y : ℝ) := ((tendsto_const_nhds (x := blockSpectral hh N j x)).inner (𝕜 := ℂ)
    ((swapBond d).tendsto_UΛ_of_frames hframe T (blockSpectral hh N i y)))
  have hr (x y : ℝ) := (Complex.continuous_re.continuousAt.tendsto.comp (h x y)).mul_const (f (x,y))
  apply (tendsto_finsetSum (spinValues hh N) fun x _ =>
    tendsto_finsetSum (spinValues hh N) fun y _ => hr x y).congr'
  filter_upwards [measuredSpin_spectral hh hframe N i,measuredSpin_spectral hh hframe N j]
    with z hi hj
  rw [spinOutcomes,integral_outcomeLaw_trace,hi.1,hj.1]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (⟪blockSpectral hh N j x,UΛ (b z) (L z) T (blockSpectral hh N i y)⟫_ℂ).re * _ = _
  rw [← hj.2 x,← hi.2 y,← spinPair_heisenberg,spinPair,outcomeProj_herm,
    heisenberg,ntr,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
    spinUnitary_adjoint,neg_neg]

end Kpz.ModeExclusion.Microscopic
