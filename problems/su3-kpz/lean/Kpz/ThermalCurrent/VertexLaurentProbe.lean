import Kpz.ThermalCurrent.VertexLaurentAdvance

/-!
# From scalar probes to the Hilbert space estimate

The charge Casimir is self-adjoint in the trace norm. A vector with
the specified Casimir eigenvalue therefore supplies a probe by
pairing with the normalized vector. Taking this vector to be the
output itself controls the norm of the entire output.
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

lemma pairing_scale (t : I) (L A : Table α ι) (z : I → ℂ) :
    pairing t L (z • A) = z t * pairing t L A := by
  rw [pairing,pairing,pack_scale,mul_smul_comm,ntr_smul]

lemma pairing_swap (t : I) (L A : Table α ι) (c : ℝ) :
    pairing t ((c:ℂ) • L) A = (c:ℂ) * pairing t L A := by
  rw [pairing,pairing,map_smul,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    smul_mul_assoc,ntr_smul]

lemma pairing_pulse (t : I) (L A : Table α ι) (a : Fin N)
    (he : star (jointSpin T D a) = jointSpin T D a) :
    pairing t L (pulse T D a A) = pairing t (pulse T D a L) A := by
  rw [pairing_eq,pairing_eq,pulse,pulse,star_sub,star_mul,star_mul,he,mul_sub,sub_mul,
    map_sub,map_sub,ntr_sub,ntr_sub,mul_assoc,mul_assoc]
  rw [← mul_assoc (star L) A,map_mul (pack t) (star L * A),ntr_mul_comm (pack t (star L * A)),
    ← map_mul]

lemma pairing_lap (t : I) (L A : Table α ι) (he : ∀ a, star (jointSpin T D a) = jointSpin T D a) :
    pairing t L (totalLap T D A) = pairing t (totalLap T D L) A := by
  have hL (f : Fin N → Table α ι) : pairing t L (∑ a, f a) = ∑ a, pairing t L (f a) := by
    simp only [pairing,map_sum,Finset.mul_sum,ntr_sum]
  have hA (f : Fin N → Table α ι) : pairing t (∑ a, f a) A = ∑ a, pairing t (f a) A := by
    simp only [pairing,map_sum,conjTranspose_sum,Finset.sum_mul,ntr_sum]
  rw [totalLap,totalLap,hL,hA]
  apply Finset.sum_congr rfl
  intro a _
  rw [pairing_pulse _ _ _ a (he a),pairing_pulse _ _ _ a (he a)]

def reader (t : I) (L : Table α ι) : Table α ι →ₗ[ℂ] ℂ where
  toFun A := (hs t L : ℂ)⁻¹ * pairing t L A
  map_add' A X := by simp only [pairing,map_add,mul_add,ntr_add]
  map_smul' z A := by
    simp only [pairing,map_smul,mul_smul_comm,ntr_smul,RingHom.id_apply,smul_eq_mul]
    ring

lemma reader_bound (t : I) (L A : Table α ι) : ‖reader t L A‖ ≤ hs t A := by
  change ‖(hs t L:ℂ)⁻¹ * pairing t L A‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs_nonneg ..)]
  rcases (hs_nonneg t L).eq_or_lt with hz|hp
  · rw [←hz,_root_.inv_zero,zero_mul]; exact hs_nonneg _ _
  exact (inv_mul_le_iff₀ hp).mpr (pairing_bound ..)

lemma reader_self (t : I) (L : Table α ι) : hs t L ≤ ‖reader t L L‖ := by
  change _ ≤ ‖(hs t L:ℂ)⁻¹ * pairing t L L‖
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs_nonneg ..)]
  rcases (hs_nonneg t L).eq_or_lt with hz|hp
  · rw [←hz,_root_.inv_zero,zero_mul]
  rw [le_inv_mul_iff₀ hp,← sq,hs_sq]
  exact Complex.re_le_norm _

def normProbe (t : I) (L : Table α ι) (he : totalLap T D L = (χ:ℂ) • L)
    (hc : Covariance M T D R) (hu : star R * R = 1) : Probe M T D R χ t where
  eval n := (reader t L).comp (advance M R ^ n)
  step n A := by rw [pow_succ]; rfl
  spin n A := by
    change (hs t L:ℂ)⁻¹ * pairing t L ((advance M R ^ n) (totalLap T D A)) =
      (χ:ℂ) * ((hs t L:ℂ)⁻¹ * pairing t L _)
    rw [hc.pow_map,pairing_lap _ _ _ hc.herm,he,pairing_swap,mul_left_comm]
  scale n z A := by
    change (hs t L:ℂ)⁻¹ * pairing t L ((advance M R ^ n) (z • A)) =
      z t * ((hs t L:ℂ)⁻¹ * pairing t L _)
    rw [advance_pow_scale,pairing_scale,mul_left_comm]
  hs n i j X := by
    let A : Table α ι := Matrix.single i j (traceOut X)
    exact (reader_bound t L ((advance M R ^ n) A)).trans
      ((advance_pow_hs M hu t A n).trans (hs_entry t X i j))

def coeffCost (X : Mat ι) := ∑ i, ∑ j, ‖X i j‖

lemma Controls.start {φ : Probe M T D R χ t} (h : Controls B p 0 φ n u)
    (hp : 0 < p) (X : Mat ι) : ‖φ.eval n (fixed α X)‖ ≤ coeffCost X * u := by
  rw [Matrix.matrix_eq_sum_single (fixed α X),map_sum,coeffCost,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [fixed_apply,show X i j • (1:Family α) = (fun _ : I => X i j) • (1:Family α) from rfl,
    single_scale,φ.scale,norm_mul]
  exact mul_le_mul_of_nonneg_left (h [] (by simp [Valid]) le_rfl hp i j) (norm_nonneg _)

lemma probe_bound (hc : Covariance M T D R) (hu : star R * R = 1) (X : Mat ι)
    (he : totalLap T D (fixed α X) = (χ:ℂ) • fixed α X)
    (hp : 0 < p) (h : ∀ φ : Probe M T D R χ t, Controls B p 0 φ n u) :
    hs t ((advance M R ^ n) (fixed α X)) ≤ coeffCost X * u := by
  let L := (advance M R ^ n) (fixed α X)
  have hl : totalLap T D L = (χ:ℂ) • L := by
    rw [show L = _ from rfl,← hc.pow_map,he,map_smul]
  let φ := normProbe t L hl hc hu
  exact (reader_self t L).trans ((h φ).start hp X)

end Kpz.ThermalCurrent.Laurent
