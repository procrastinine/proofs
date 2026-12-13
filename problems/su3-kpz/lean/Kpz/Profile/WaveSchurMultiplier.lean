module

public import Kpz.Profile.WaveSchurHalfLine
public import Kpz.Profile.WaveSchurSeries

/-!
# Real diagonal operators on the one-sided Fourier space
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle


def acts (D : Op Seq) (a : ℕ → ℝ) : Prop := ∀ n, D (std n) = a n • std n

lemma acts.unique {D E : Op Seq} {a : ℕ → ℝ} (h : acts D a) (k : acts E a) :
    D = E := ext std (fun n => (h n).trans (k n).symm)

private lemma self_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (v : HilbertBasis ℕ ℂ E)
    {D : Op E} {a : ℕ → ℝ} (h : ∀ n, D (v n) = a n • v n) : IsSelfAdjoint D := by
  change star D = D
  apply ext v
  intro n
  apply test v
  intro j
  rw [star_eq_adjoint,adjoint_inner_right,h,h,← Complex.coe_smul,← Complex.coe_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,orthonormal_iff_ite.mp v.orthonormal]
  by_cases hj : j = n <;> simp [hj]

lemma acts.self {D : Op Seq} {a : ℕ → ℝ} (h : acts D a) : IsSelfAdjoint D :=
  self_inner std (a:=a) h

private theorem make (a : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K) (ha : ∀ n, |a n| ≤ K) :
    ∃ D : Op Seq, acts D a ∧ ‖D‖ ≤ K := by
  let T (i : ℕ) : Op ℂ := a i • (1 : Op ℂ)
  have ht (i : ℕ) : ‖T i‖ ≤ K := by simpa [T,norm_smul] using ha i
  refine ⟨lp.mapCLM 2 T hk ht,?_,lp.norm_mapCLM_le 2 T hk ht⟩
  intro n
  apply lp.ext
  funext i
  change T i (std n i) = a n • std n i
  rw [show std n = lp.single 2 n 1 from std.repr_self n,lp.single_apply]
  by_cases he : i = n <;> simp [T,he]

lemma acts.bound {D : Op Seq} {a : ℕ → ℝ} (h : acts D a) {K : ℝ} (hk : 0 ≤ K)
    (ha : ∀ n, |a n| ≤ K) : ‖D‖ ≤ K := by
  obtain ⟨R,g,f⟩ := make a hk ha
  exact (h.unique g).symm ▸ f

open scoped Classical in
def diag (a : ℕ → ℝ) : Op Seq :=
  if h : ∃ D : Op Seq, acts D a then h.choose else 0

lemma diag_spec (a : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K) (ha : ∀ n, |a n| ≤ K) :
    acts (diag a) a := by
  obtain ⟨R,g,_⟩ := make a hk ha
  have ex : ∃ D : Op Seq, acts D a := ⟨R,g⟩
  rw [diag,dite_eq_left ex]
  exact ex.choose_spec

def forward : Op Seq := lift (std.orthonormal.comp Nat.succ Nat.succ_injective)

lemma forward_std (i : ℕ) : forward (std i) = std (i+1) := lift_std _ i

lemma forward_star (i : ℕ) : star forward (std (i+1)) = std i := by
  apply test std
  intro j
  rw [star_eq_adjoint,adjoint_inner_right,forward_std]
  simp [orthonormal_iff_ite.mp std.orthonormal]

lemma forward_zero : star forward (std 0) = 0 := by
  apply test std
  intro j
  rw [star_eq_adjoint,adjoint_inner_right,forward_std]
  simp [orthonormal_iff_ite.mp std.orthonormal]

lemma forward_norm : ‖forward‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖(std.orthonormal.comp Nat.succ Nat.succ_injective).orthogonalFamily.linearIsometry v‖ ≤ _
  rw [LinearIsometry.norm_map,one_mul]

end Kpz.Profile.Schur.HalfLine
