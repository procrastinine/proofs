import Kpz.ThermalCurrent.VertexLaurentSweep

/-!
# The total Casimir and the crossed transfer

Each application of the crossed transfer has two effects on a word.
In its original degree we obtain the Laplacian of the simultaneous
spin action up to a cubic error in the reciprocal rapidity. All
corrections to that formula have strictly higher relative degree.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A L : Table α ι} {R S : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

variable {T : Fin N → Family α} {V₀ : Fin N → Mat (Fin d)} {R₀ : Table β (Fin d)} {c₀ : I → ℂ}

def bead (Z : Family α) (X : Mat ι) := Matrix.scalar ι Z * fixed α X

def jointSpin (T : Fin N → Family α) (D : Fin N → Mat ι) (a : Fin N) :=
  Matrix.scalar ι (T a) + fixed α (D a)

def pulse (T : Fin N → Family α) (D : Fin N → Mat ι) (a : Fin N) (A : Table α ι) :=
  jointSpin T D a * A - A * jointSpin T D a

def totalLap (T : Fin N → Family α) (D : Fin N → Mat ι) (A : Table α ι) :=
  ∑ a, pulse T D a (pulse T D a A)

lemma bead_entry (Z : Family α) (X : Mat ι) (i j : ι) :
    bead Z X i j = Z * fixed α X i j := by
  rw [bead,Matrix.scalar_apply,Matrix.diagonal_mul]

lemma pulse_add (a : Fin N) (A L : Table α ι) :
    pulse T D a (A+L) = pulse T D a A + pulse T D a L := by
  unfold pulse
  rw [mul_add,add_mul,add_sub_add_comm]

lemma pulse_bead (a : Fin N) (Z : Family α) (X : Mat ι) :
    pulse T D a (bead Z X) =
    bead (T a * Z-Z*T a) X + bead Z (D a * X - X * D a) := by
  simp only [pulse,jointSpin,bead,map_sub,map_mul,add_mul,mul_add,sub_mul,mul_sub]
  rw [← mul_assoc (fixed α (D a)),← scalar_fixed,mul_assoc,
     mul_assoc (Matrix.scalar ι Z) (fixed α X) (Matrix.scalar ι (T a)),← scalar_fixed (T a)]
  simp only [mul_assoc]
  abel

lemma totalLap_bead (Z : Family α) (X : Mat ι) (i j : ι) :
    totalLap T D (bead Z X) i j =
      ((differentiate T Z).prod (entryData D (fixed α X) i j)).lap := by
  have h (a : Fin N) : fixed α (D a * X - X * D a) =
      fixed α (D a) * fixed α X - fixed α X * fixed α (D a) := by rw [map_sub,map_mul,map_mul]
  simp only [totalLap,pulse_bead,pulse_add,Matrix.sum_apply,Matrix.add_apply,bead_entry,
    Data.prod,differentiate,entryData,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sub (fixed α) (D a * (D a * X - X * D a)),map_mul (fixed α),
    map_mul (fixed α) _ (D a),h]
  abel

def hit (M : Exchange α β) (R : Table β ι) (A : Table α ι) : Table (Pair α β) ι :=
  crossed M (freshTable α R * earlierTable β A * star (freshTable α R))

def transfer (M : Exchange α β) (R : Table β ι) (A : Table α ι) : Table α ι :=
  traceOut.mapMatrix (hit M R A)

lemma hit_bead (Z : Family α) (X : Mat ι) (i j : ι) :
    hit M R (bead Z X) i j = M.act (left β Z) *
      crossed M (freshTable α R * fixed (Pair α β) X * star (freshTable α R)) i j := by
  have hm : freshTable α R * Matrix.scalar ι (left β Z) =
      Matrix.scalar ι (left β Z) * freshTable α R := by
    ext a b : 1
    rw [Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,fresh_apply,(commute ..).eq]
  rw [hit,bead,map_mul (earlierTable β),earlier_scalar,earlier_fixed,← mul_assoc,hm,
    mul_assoc (Matrix.scalar ι (left β Z)),mul_assoc (Matrix.scalar ι (left β Z)),
    map_mul (crossed M)]
  have he : crossed M (Matrix.scalar ι (left β Z)) = Matrix.scalar ι (M.act (left β Z)) := by
    ext a b : 1
    change M.act (Matrix.scalar ι _ a b) = _
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply]
    split <;> simp
  rw [he,Matrix.scalar_apply,Matrix.diagonal_mul]

lemma hit_approx (hp : Passage B M J T V₀ R₀ c₀) (hr : Sweep B M J D R c)
    {w : List (Index d)} (hw : Valid w) (X : Mat ι) (i j : ι) :
    Approx B M J (weight Index.degree w)
      ((differentiate T (tokens B w)).prod (entryData D (fixed α X) i j))
      (hit M R (bead (tokens B w) X) i j) := by
  rw [hit_bead]
  exact (hp.moved_word hw).prod (hr.approx X i j)

def defect (M : Exchange α β) (J : Noise τ β N) (T : Fin N → Family α)
    (D : Fin N → Mat ι) (R : Table β ι) (A : Table α ι) :=
  transfer M R A - A - J.μ • totalLap T D A

lemma transfer_expansion (hp : Passage B M J T V₀ R₀ c₀) (hr : Sweep B M J D R c)
    {w : List (Index d)} (hw : Valid w) (X : Mat ι) (i j : ι) (p : ℕ) :
    let k := weight Index.degree w
    ∃ U W H : Family (Pair α β), Homogeneous B τ k 3 U ∧ Expansion B τ (k+1 ≤ ·) 0 W ∧
      Dirty B M p H ∧
      defect M J T D R (bead (tokens B w) X) i j = traceOut U + traceOut W + traceOut H := by
  obtain ⟨Y,hY,hA⟩ := hit_approx hp hr hw X i j
  obtain ⟨W,hW,hH⟩ := hp.resolves.to_degree hA p
  refine ⟨_,W,_,hY.drift,hW.expand τ,hH,?_⟩
  rw [defect,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,totalLap_bead,bead_entry]
  rw [map_sub,map_sub,expect_eq,traceOut_old,traceOut_old,Noise.second]
  have hz (Z : Family α) : traceOut (J.μ • left β Z) = J.μ • Z := by
    have h : J.μ • left β Z = left β (J.μ • Z) :=
      funext fun t => (map_smul (auxHom (α t) (β t)) (J.μ t) (Z t)).symm
    rw [h,traceOut_old]
  rw [hz,map_sub,map_sub]
  change traceOut _ - _ - _ = _
  rw [show ((differentiate T (tokens B w)).prod (entryData D (fixed α X) i j)).val =
    tokens B w * fixed α X i j from rfl]
  abel

end Kpz.ThermalCurrent.Laurent
