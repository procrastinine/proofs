import Kpz.ThermalRegister.CutComparator
import Kpz.ThermalRegister.CutSplitIndex

/-!
# The product Gibbs expectation at a split bond

For matrices from the two half algebras the two register factors still
multiply in their original order. Only the physical expectation splits.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d]

lemma gibbs_separate {p : ℕ} {H K X Y : Obs d n} (hH : Before p H) (hK : After p K)
    (hx : Before p X) (hy : After p Y) (β : ℝ) :
    gibbs (H+K) β (X*Y) = gibbs H β X * gibbs K β Y := by
  rw [Auxiliary.gibbs_ntr,Auxiliary.gibbs_ntr,Auxiliary.gibbs_ntr,
    weight_split (commute_separate hH hK),
    Matrix.mul_assoc,← Matrix.mul_assoc (weight K β),
    (commute_separate hx (hK.boltzmann β)).symm.eq,Matrix.mul_assoc X,
    ← Matrix.mul_assoc (weight H β) X,ntr_separate ((hH.boltzmann β).mul hx)
      ((hK.boltzmann β).mul hy),ntr_separate (hH.boltzmann β) (hK.boltzmann β),
    div_mul_div_comm]

def halfEnergy (η : Bond d) (b : Bool) (n : ℕ) :=
  nearH η (endSite b (edges n)) (halfEdges b n)

def splitEnergy (η : Bond d) (n : ℕ) := halfEnergy η false n + halfEnergy η true n

lemma splitFree_eq_site (η : Bond d) (n : ℕ) :
    splitFree η α n = siteHom α _ (splitEnergy η n) := by
  rw [splitFree,padHalf_patch,padHalf_patch,splitEnergy,map_add]
  rfl

lemma leftEnergy_before (η : Bond d) (n : ℕ) : Before (n+2) (halfEnergy η false n) := by
  rw [halfEnergy,← halfBonds]
  exact (pad_before _).mono (by intro i hi; simp [halfStart,halfEdges]; omega)

lemma rightEnergy_after (η : Bond d) (n : ℕ) : After (n+2) (halfEnergy η true n) := by
  rw [halfEnergy,← halfBonds]
  exact pad_after _

lemma halfEnergy_herm (η : Bond d) (b : Bool) (n : ℕ) :
    (halfEnergy η b n)ᴴ = halfEnergy η b n :=
  bondEnergy_herm _ _

lemma splitEnergy_herm (η : Bond d) (n : ℕ) : (splitEnergy η n)ᴴ = splitEnergy η n := by
  rw [splitEnergy,conjTranspose_add,halfEnergy_herm,halfEnergy_herm]

lemma gibbs_split {X Y : Obs d (edges n+1)} (η : Bond d) (β : ℝ)
    (hx : Before (n+2) X) (hy : After (n+2) Y) :
    gibbs (splitEnergy η n) β (X*Y) =
      gibbs (splitEnergy η n) β X * gibbs (splitEnergy η n) β Y := by
  have hL := leftEnergy_before η n
  have hR := rightEnergy_after η n
  have h₁ := halfEnergy_herm η false n
  have h₂ := halfEnergy_herm η true n
  rw [splitEnergy,gibbs_separate hL hR hx hy,gibbs_sum_left h₁ h₂ hL hR hx,
    gibbs_sum_right h₁ h₂ hL hR hy]

omit [NeZero d] in
lemma Half.blocks {b : Bool} {X : Joint α d n} (h : Half b k X) (a c : α) :
    Avoid (fun j => if b then j.val < k else k ≤ j.val) (block a c X) := by
  intro j hj u v
  have he := h j hj u v
  rw [SU_E] at he
  exact (commutes_site_blocks.mp he a c).eq

def registerMean (η : Bond d) (β : ℝ) (X : Joint α d (edges n+1)) : Matrix α α ℂ :=
  Matrix.of fun i j => gibbs (splitEnergy η n) β (block i j X)

variable (η : Bond d) (β : ℝ) {X Y : Joint α d (edges n+1)}

lemma registerMean_mul {b : Bool} (hx : Half b (n+2) X) (hy : Half (!b) (n+2) Y) :
    registerMean η β (X*Y) = registerMean η β X * registerMean η β Y := by
  ext i j
  simp only [registerMean,Matrix.mul_apply,Matrix.of_apply,block_mul,gibbs_sum]
  refine sum_congr rfl fun k _ => ?_
  cases b
  · exact gibbs_split η β (hx.blocks _ _) (hy.blocks _ _)
  · have h₁ : Before (n+2) (block k j Y) := hy.blocks _ _
    have h₂ : After (n+2) (block i k X) := hx.blocks _ _
    rw [(commute_separate h₁ h₂).symm.eq,gibbs_split η β h₁ h₂,mul_comm]

lemma gibbs_registerMean [Nonempty α] (X : Joint α d (edges n+1)) :
    gibbs (splitFree η α n) β X = ntr (registerMean η β X) := by
  rw [splitFree_eq_site,gibbs_joint,ptrA_blocks,gibbs_smul,gibbs_sum]
  rfl

lemma gibbs_halves [Nonempty α] {b : Bool} (hx : Half b (n+2) X) (hy : Half (!b) (n+2) Y) :
    gibbs (splitFree η α n) β (X*Y) = ntr (registerMean η β X * registerMean η β Y) := by
  rw [gibbs_registerMean,registerMean_mul η β hx hy]


lemma registerMean_aux (n : ℕ) (M : Matrix α α ℂ) :
    registerMean (n:=n) η β (auxHom α _ M) = M := by
  ext i j
  rw [registerMean,Matrix.of_apply,block_aux,gibbs_smul,gibbs_one _ _ (splitEnergy_herm _ _),mul_one]

lemma registerMean_site (A : Obs d (edges n+1)) :
    registerMean η β (siteHom α _ A) = gibbs (splitEnergy η n) β A • (1 : Matrix α α ℂ) := by
  ext i j
  rw [registerMean,Matrix.of_apply,block_site,gibbs_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

omit [Fintype α] [DecidableEq α] in
lemma registerMean_sub (X Y : Joint α d (edges n+1)) :
    registerMean η β (X-Y) = registerMean η β X - registerMean η β Y := by
  ext i j
  simp only [registerMean,Matrix.of_apply,map_sub,gibbs_sub,Matrix.sub_apply]

omit [Fintype α] [DecidableEq α] in
lemma registerMean_star (X : Joint α d (edges n+1)) :
    registerMean η β Xᴴ = (registerMean η β X)ᴴ := by
  ext i j
  simp only [registerMean,Matrix.of_apply,block_star,Matrix.conjTranspose_apply,
    Complex.star_def,gibbs_star _ _ _ (splitEnergy_herm _ _)]

omit [NeZero d] in
lemma Half.aux (b : Bool) (k n : ℕ) (M : Matrix α α ℂ) :
    Half b k (auxHom α (Cfg d n) M) := by
  intro j _ u v
  rw [SU_E,aux_site_comm]

omit [NeZero d] in
lemma Middle.aux (n r : ℕ) (M : Matrix α α ℂ) :
    Middle n r (auxHom α (Cfg d (edges n+1)) M) := by
  intro b j _ u v
  rw [SU_E,aux_site_comm]

omit [NeZero d] in
lemma Half.sub {b : Bool} (hx : Half b (n+2) X) (hy : Half b (n+2) Y) :
    Half b (n+2) (X-Y) :=
  fun i hi => (SU α i).comm_sub (hx i hi) (hy i hi)

omit [NeZero d] in
lemma Middle.sub {r : ℕ} (hx : Middle n r X) (hy : Middle n r Y) :
    Middle n r (X-Y) :=
  fun b i hi => (SU α i).comm_sub (hx b i hi) (hy b i hi)

lemma gibbs_padHalf [Nonempty α] (b : Bool) (n : ℕ) (A : Joint α d (halfEdges b n+1)) :
    gibbs (splitFree η α n) β (padHalf b n A) =
      gibbs (free η α (halfEdges b n)) β A := by
  rw [splitFree_eq_site,gibbs_joint,padHalf_apply,ptrA_pad,free,gibbs_joint,
    ← pad_gibbs (halfFits b n) (η.HZ_conjTranspose 0 _) (ptrA A) β,halfBonds]
  cases b
  · exact gibbs_sum_left (halfEnergy_herm _ _ _) (halfEnergy_herm _ _ _)
      (leftEnergy_before _ _) (rightEnergy_after _ _)
      ((pad_before _).mono (by intro i hi; simp [halfStart,halfEdges]; omega)) _
  · exact gibbs_sum_right (halfEnergy_herm _ _ _) (halfEnergy_herm _ _ _)
      (leftEnergy_before _ _) (rightEnergy_after _ _) (pad_after _) _

lemma norm_padHalf [Nonempty α] (b : Bool) (n : ℕ) (A : Joint α d (halfEdges b n+1)) :
    thermalNorm (splitFree η α n) β (padHalf b n A) =
      thermalNorm (free η α (halfEdges b n)) β A := by
  rw [thermalNorm,thermalNorm,← show padHalf b n Aᴴ = (padHalf b n A)ᴴ from map_star _ _,
      ← map_mul,gibbs_padHalf]

end Auxiliary
end Kpz.ThermalTransport
