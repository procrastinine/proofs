module

public import Kpz.Profile.WaveSquareResidual

/-!
# Distances in the overlap of independent frames

A right rotation in the complement of the retained columns preserves the
full Haar measure. Induction on the number of columns gives both the law of
each distance and almost sure invertibility of the Gram matrix. Nothing is
assumed about the orientation of either of the two deterministic frames.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n p : ℕ} (W : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin p) ℂ)

def overlap (G : Group d) : Matrix (Fin n) (Fin p) ℂ := Wᴴ * (G.val * V)

lemma continuous_overlap : Continuous (overlap W V) := by
  unfold overlap
  fun_prop

theorem inverse_overlap (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) (hn : p ≤ n)
    (hd : n ≤ d) (i : Fin p) :
    BetaLaw (haar d) (fun G => gramValue (overlap W V G) i) (n-p+1) (d-p+1) := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hv' := omit_iso hv i
    have hpos : ((omitColumn V i)ᴴ * omitColumn V i).PosDef := by
      rw [hv']
      exact Matrix.PosDef.one
    obtain ⟨F,hf,ho⟩ := complement (omitColumn V i) hpos
      (show k+(d-k)=d by omega)
    have h : Complementary (omitColumn V i) F := ⟨hv',hf,ho,by omega⟩
    have hb : ∀ᵐ G ∂haar d,
        ((overlap W (omitColumn V i) G)ᴴ * overlap W (omitColumn V i) G).PosDef := by
      by_cases hk : 0 < k
      · have hβ := ih (omitColumn V i) hv' (by omega) ⟨0,hk⟩
        exact hβ.positive_ae.mono fun _ he => gram_positive he
      have : IsEmpty (Fin k) := ⟨fun t => hk (Nat.zero_lt_of_lt t.isLt)⟩
      exact Filter.Eventually.of_forall fun _ =>
        Matrix.PosDef.conjTranspose_mul_self _ fun _ _ _ => Subsingleton.elim _ _
    rw [show n-(k+1)+1=n-k by omega,show d-(k+1)+1=d-k by omega]
    apply average h.insert h.continuous (gram_measurable (continuous_overlap W V) i)
    filter_upwards [hb] with G hg
    have hs : Wᴴ * G.val * (Wᴴ * G.val)ᴴ = 1 := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc G.val G.valᴴ,show G.val*G.valᴴ=1 from G.property.2,Matrix.one_mul,hw]
    unfold overlap at hg
    rw [← Matrix.mul_assoc Wᴴ G.val] at hg
    have he := residual hv h hs hg (by omega)
    simpa only [overlap,Submonoid.coe_mul,Matrix.mul_assoc] using he

theorem positive_overlap (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hn : p ≤ n) (hd : n ≤ d) :
    ∀ᵐ G ∂haar d, ((overlap W V G)ᴴ * overlap W V G).PosDef := by
  by_cases hp : 0 < p
  · exact (inverse_overlap W V hw hv hn hd ⟨0,hp⟩).positive_ae.mono
      fun _ he => gram_positive he
  have : IsEmpty (Fin p) := ⟨fun t => hp (Nat.zero_lt_of_lt t.isLt)⟩
  exact Filter.Eventually.of_forall fun _ =>
    Matrix.PosDef.conjTranspose_mul_self _ fun _ _ _ => Subsingleton.elim _ _

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
