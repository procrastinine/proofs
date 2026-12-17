import Kpz.ThermalCurrent.VertexLaurentPack

/-!
# Trace contraction of the crossed transfer

Taking the normalized trace over a fresh register is an orthogonal
projection in the Hilbert space of operators. The other operations
here are conjugations by unitaries.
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

variable {χ u v : ℝ} {t : I} {w : List (Index d)}

def hs (t : I) (A : Table α ι) := normalizedHS (pack t A)

def pairing (t : I) (L A : Table α ι) := ntr ((pack t L)ᴴ * pack t A)

lemma hs_nonneg (t : I) (A : Table α ι) : 0 ≤ hs t A := normalizedHS_nonneg _

lemma hs_sq (t : I) (A : Table α ι) : hs t A ^ 2 = (pairing t A A).re :=
  normalizedHS_sq _

lemma pairing_eq (t : I) (L A : Table α ι) :
    pairing t L A = ntr (pack t (star L * A)) := by
  rw [pairing,map_mul,pack_star]

lemma pairing_bound (t : I) (L A : Table α ι) :
    ‖pairing t L A‖ ≤ hs t L * hs t A := by
  apply (norm_tauA_mul_le (pack t L)ᴴ (pack t A)).trans
  unfold hs
  suffices normalizedHS (pack t L)ᴴ = normalizedHS (pack t L) by rw [this]
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _)).mp
  rw [normalizedHS_sq,normalizedHS_sq,conjTranspose_conjTranspose]
  exact congrArg Complex.re (ntr_mul_comm _ _)

lemma hs_earlier (t : I) (A : Table α ι) : hs t (earlierTable β A) = hs t A := by
  apply (sq_eq_sq₀ (hs_nonneg ..) (hs_nonneg ..)).mp
  rw [hs_sq,hs_sq,pairing_eq,pairing_eq,← earlier_star,← map_mul,ntr_earlier]

lemma pairing_earlier (t : I) (A : Table α ι) (U : Table (Pair α β) ι) :
    pairing t (earlierTable β A) U = pairing t A (traceOut.mapMatrix U) := by
  have he : traceOut.mapMatrix (earlierTable β (star A)*U) =
      star A * traceOut.mapMatrix U := by
    ext i j : 1
    change traceOut ((earlierTable β (star A)*U) i j) = _
    rw [Matrix.mul_apply,Matrix.mul_apply,map_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact traceOut_left _ _
  rw [pairing_eq,pairing_eq,← earlier_star,← he,ntr_traceOut]

lemma hs_partial (t : I) (U : Table (Pair α β) ι) :
    hs t (traceOut.mapMatrix U) ≤ hs t U := by
  let L := traceOut.mapMatrix U
  have h : hs t L ^ 2 ≤ hs t L * hs t U := by
    rw [hs_sq,← pairing_earlier]
    exact (Complex.re_le_norm _).trans ((pairing_bound ..).trans (by rw [hs_earlier]))
  rcases (hs_nonneg t L).eq_or_lt with hz|hp
  · exact hz.ge.trans (hs_nonneg ..)
  rw [sq] at h
  exact le_of_mul_le_mul_left h hp

lemma hs_single (t : I) (X : Family α) (a b : ι) :
    hs t (Matrix.single a b X) ≤ normalizedHS (X t) := by
  apply (sq_le_sq₀ (hs_nonneg ..) (normalizedHS_nonneg _)).mp
  rw [hs_sq,pairing,pack_single,conjTranspose_kronecker,← mul_kronecker_mul,
    ntr_kronecker,conjTranspose_single,single_mul_single_same,star_one,mul_one]
  have ht : ntr (Matrix.single b b (1:ℂ)) = ((Fintype.card ι : ℝ)⁻¹ : ℝ) := by
    simp [ntr,Matrix.trace]
  rw [ht,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  change (Gate.tauA _).re * _ ≤ _
  rw [← normalizedHS_sq]
  have : Nonempty ι := ⟨b⟩
  exact mul_le_of_le_one_right (sq_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α:=ι)))

lemma hs_entry (t : I) (X : Family (Pair α β)) (a b : ι) :
    hs t (Matrix.single a b (traceOut X)) ≤ normalizedHS (X t) := by
  have he : Matrix.single a b (traceOut X) = traceOut.mapMatrix (Matrix.single a b X) := by
    ext i j : 1
    change _ = traceOut (Matrix.single a b X i j)
    rw [Matrix.single_apply,Matrix.single_apply]
    split <;> simp
  rw [he]
  exact (hs_partial ..).trans (hs_single ..)

lemma hs_crossed (t : I) (U : Table (Pair α β) ι) :
    hs t (crossed M U) = hs t U := by
  let C := auxHom (α t × β t) ι (M.U t)
  have hc : Cᴴ * C = 1 := by
    unfold C
    rw [conjTranspose_auxHom,← map_mul,
      show (M.U t)ᴴ * M.U t = 1 from congrFun M.unit t,map_one]
  have he := normalizedHS_conj (U:=Cᴴ) (by rwa [conjTranspose_conjTranspose]) (pack t U)
  rw [conjTranspose_conjTranspose] at he
  rw [hs,hs,pack_crossed]
  exact he

lemma hs_transfer (t : I) (A : Table α ι) (hu : star R * R = 1) :
    hs t (transfer M R A) ≤ hs t A := by
  refine (hs_partial t _).trans ?_
  rw [hit,hs_crossed]
  let Y := freshTable α R
  have hy : star Y * Y = 1 := by
    unfold Y
    rw [← fresh_star,← map_mul,hu,map_one]
  have he := normalizedHS_conj (U:=(pack t Y)ᴴ)
    (by rw [conjTranspose_conjTranspose,← pack_star,← map_mul,hy,map_one])
    (pack t (earlierTable β A))
  rw [conjTranspose_conjTranspose] at he
  rw [hs,map_mul,map_mul,pack_star,he]
  exact (hs_earlier ..).le

end Kpz.ThermalCurrent.Laurent
