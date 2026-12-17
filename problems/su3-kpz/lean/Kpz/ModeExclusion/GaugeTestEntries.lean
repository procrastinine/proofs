import Kpz.ModeExclusion.GaugeTestSums

/-!
# A single spectral integral for each pair of differences

Polarization takes place before any limit. All four entries are
integrable for the finite spectral measure by the comparison with a
view of the same ordered word.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

def cross (X Y : ℝ × Ω → ℂ) (w : ℝ × Ω) :=
  (conj (X w) * Y w).re / Dk w.1^2

omit [MeasurableSpace Ω] in
lemma cross_four (X Y U V : ℝ × Ω → ℂ) (w : ℝ × Ω) :
    cross (X-Y) (U-V) w = (cutDensity X V w + cutDensity Y U w -
      cutDensity X U w - cutDensity Y V w)/2 := by
  simp only [cross,Pi.sub_apply,cutDensity,← add_div,← sub_div,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

variable (J : JointRows hS q Q κ)
  (a : Index α β j → Fin (d-1)) (l : Index α β j → RowLabel) (b : α → Bool)

def suffix (N : ℝ) (x : Boundary j) :=
  J.listFactor a l N ((cuts β j b).right x)

lemma suffix_int (g : Geometry l R N) (x y : Boundary j) :
    Integrable (cutDensity (suffix J a l b N x) (suffix J a l b N y))
      (brillouin ⊗ₘ κ) := by
  have hs := g.separated (word_nodup (β:=β) (j:=j) b false)
  obtain ⟨_,hV,_⟩ := permute_exists _ (planeLaws_invariant d (Cell.height ∘ a))
    (word_perm b) hs
  let F := (cuts β j b).entry hV
  exact ((F x).physical (F y) J a g (word_nodup b false)).1

lemma four_integral (g : Geometry l R N) (x y z w : Boundary j) :
    let F := suffix J a l b N
    Integrable (cross (F x-F y) (F z-F w)) (brillouin ⊗ₘ κ) ∧
    four ((cuts β j b).factorTable a l N J) x y z w =
      (∫ p, cross (F x-F y) (F z-F w) p ∂brillouin ⊗ₘ κ) / N^2 := by
  intro F
  have hi (x y) : Integrable (cutDensity (F x) (F y)) (brillouin ⊗ₘ κ) :=
    suffix_int J a l b g x y
  have hu : Integrable (fun p => cutDensity (F x) (F w) p + cutDensity (F y) (F z) p)
      (brillouin ⊗ₘ κ) := (hi x w).add (hi y z)
  have hv : Integrable (fun p => cutDensity (F x) (F w) p + cutDensity (F y) (F z) p -
      cutDensity (F x) (F z) p) (brillouin ⊗ₘ κ) := hu.sub (hi x z)
  constructor
  · exact ((hv.sub (hi y w)).div_const 2).congr
      (.of_forall fun p => (cross_four _ _ _ _ p).symm)
  change four (fun r t => cutVariance N κ (F r) (F t)) x y z w = _
  unfold four cutVariance
  simp_rw [cross_four]
  rw [integral_div,integral_sub hv (hi y w),integral_sub hu (hi x z),
    integral_add (hi x w) (hi y z)]
  ring

def leftDiff (N : ℝ) (t : Bool) (i : Fin j) :=
  suffix J a l b N (t,false,i) - suffix J a l b N (t,true,i)

def timeDiff (N : ℝ) (i : Fin j) :=
  suffix J a l b N (true,false,i) - suffix J a l b N (false,false,i)

def sheet (N : ℝ) (k : ℕ) :=
  J.listFactor a l N (region α β ((List.finRange j).drop k))

def side (N : ℝ) (t : Bool) := J.listFactor a l N (flank β j b t)

lemma suffix_eq (N : ℝ) (x : Boundary j) (w : ℝ × Ω) :
    suffix J a l b N x w =
      sheet J a l N (position x.2) w * side J a l b N x.1 w :=
  factor_split J a l N (List.Perm.refl _) w

lemma leftDiff_eq (N : ℝ) (t : Bool) (i : Fin j) (w : ℝ × Ω) :
    leftDiff J a l b N t i w =
      (sheet J a l N i w - sheet J a l N (i.val+1) w) * side J a l b N t w := by
  simp only [leftDiff,Pi.sub_apply,suffix_eq,position,Bool.false_eq_true,↓reduceIte,
    Nat.add_zero,sub_mul]

lemma timeDiff_eq (N : ℝ) (i : Fin j) (w : ℝ × Ω) :
    timeDiff J a l b N i w =
      sheet J a l N i w * (side J a l b N true w - side J a l b N false w) := by
  simp only [timeDiff,Pi.sub_apply,suffix_eq,position,Bool.false_eq_true,↓reduceIte,
    Nat.add_zero,mul_sub]

end Kpz.Profile.Gauge.Chain
