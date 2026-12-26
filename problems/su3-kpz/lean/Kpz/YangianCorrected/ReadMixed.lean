import Kpz.YangianCorrected.MixedChart
import Kpz.YangianCorrected.MixedProduct
import Kpz.YangianCorrected.ReadSpin

/-!
# Reading a rotation from a nonzero spin

The rotated spin determines all pair products. When both parities
occur, an operator connecting them also determines the sign. Undoing
the rotation on this operator recovers every linear coefficient.
-/

noncomputable section
open Matrix Finset Kpz.Profile Kpz.Setting
open scoped Kronecker
namespace Kpz.Yangian.Corrected.Spin
open Fundamental

variable {ω κ ν : Type} [Fintype ω] [DecidableEq ω] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {C : Type*} [CommRing C] [Algebra ℂ C] {g : Block C} {R : Subalgebra ℂ C}
  {S : Triple (Matrix ω ω ℂ)}

theorem undo_read (A : Atlas S) (B H : Chart S) (D : Matrix ω ω ℂ)
    (hg : g 0 0*g 1 1-g 0 1*g 1 0 = 1) :
    extend C (B.p*D*H.q) =
      tensor (fun _ => g)*(extend C B.p*readAt A g D*extend C H.q)*tensor (fun _ => sharp g) := by
  have hu : extend C D = A.action g*readAt A g D*A.action (sharp g) := by
    rw [readAt,← Matrix.mul_assoc,← Matrix.mul_assoc,A.right hg,Matrix.one_mul,
      Matrix.mul_assoc,A.right hg,Matrix.mul_one]
  rw [extend_mul,extend_mul,hu,← Matrix.mul_assoc,← Matrix.mul_assoc,A.projects hg B.target,
    Matrix.mul_assoc _ (A.action (sharp g)),A.fits (sharp_det hg) H.source]
  simp only [Matrix.mul_assoc]

theorem read_mixed [Nonempty ω] (A : Atlas S) (hn : ¬ ∃ n, Pure S n)
    (hg : g 0 0*g 1 1-g 0 1*g 1 0 = 1) (hr : ∀ i j k l, g i j*g k l ∈ R)
    (hm : ∀ x y, Inside R (readAt A g (Matrix.single x y 1))) (i j : Fin 2) : g i j ∈ R := by
  obtain ⟨e,f,he,hf,hne⟩ := A.mixed hn
  obtain ⟨x,y,hxy⟩ := chart_unit he hf
  refine Inside.coefficient ?_ hxy
  rw [undo_read A (A.chart e) (A.chart f) _ hg]
  exact inside_tensor_mul hr hne (((Inside.const _).mul (hm x y)).mul (Inside.const _)) i j

def siteMeasurements (X : Cartesian (Mat ω)) : (Fin 2 × Fin 2) ⊕ (ω × ω) → Mat ω :=
  Sum.elim (fun p => Rotor.pauli X p.1 p.2) (fun p => Matrix.single p.1 p.2 1)

theorem site_reads [Nonempty ω] {X : Cartesian (Mat ω)} (v : Cartesian.Vector X X)
    (hn : X 2 ≠ 0) (hs : Scalar (Cartesian.basis X) (Rotor.pauli X)) :
    Reads (Cartesian.basis X) (siteMeasurements X) false ∨
      (∃ n, Pure (Cartesian.basis X) n ∧ Reads (Cartesian.basis X) (siteMeasurements X) true) := by
  have h : Reads (Cartesian.basis X) (siteMeasurements X) true := by
    intro B _ _ A g R hg hm
    exact read_spin v hn hs A hg (fun i j => hm (.inl (i,j)))
  by_cases hp : ∃ n, Pure (Cartesian.basis X) n
  · obtain ⟨n,hp⟩ := hp
    exact Or.inr ⟨n,hp,h⟩
  left
  intro B _ _ A g R hg hm
  exact read_mixed A hp hg (h A g R hg hm) (fun x y => hm (.inr (x,y)))

end Kpz.Yangian.Corrected.Spin
