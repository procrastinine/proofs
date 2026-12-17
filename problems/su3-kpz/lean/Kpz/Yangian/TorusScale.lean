import Kpz.Yangian.SimpleRoots

/-!
# Changing the invariant metric

Rescaling the orthonormal generators by a nonzero real number rescales
the structure constants by the same number, and the split Casimir and
the boundary coefficient by its square. The site, bond and represented
observables remain unchanged after inverse rescaling of their coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Rescale

variable {t : ℝ} (ht : t ≠ 0)

def algebra (G : LieAlg N) (ht : t ≠ 0) : LieAlg N where
  f b c e := t * G.f b c e
  f_anti b c e := by rw [G.f_anti b,mul_neg]
  f_cyc b c e := by rw [G.f_cyc b]
  Cadj := t^2 * G.Cadj
  Cadj_pos := mul_pos (sq_pos_of_ne_zero ht) G.Cadj_pos
  casimir c g := by
    calc
      _ = t^2 * ∑ b, ∑ e, G.f b c e * G.f b g e := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [G.casimir,mul_ite,mul_zero]
  simple M h := G.simple M (fun b v hv => by
    apply (M.smul_mem_iff ht).mp
    have he := h b v hv
    simpa only [Pi.smul_def,smul_eq_mul,mul_assoc,Finset.mul_sum] using he)

def representation (V : Rep G (Fin d)) (ht : t ≠ 0) : Rep (algebra G ht) (Fin d) where
  T a := (t:ℂ) • V.T a
  herm a := by rw [conjTranspose_smul,V.herm,Complex.star_def,Complex.conj_ofReal]
  comm a b := by
    simp only [smul_mul_assoc,mul_smul_comm,← smul_sub,V.comm,algebra,
      Complex.ofReal_mul,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun _ _ => by congr 1; ring
  irred M hm := V.irred M (fun a => by
    have he := hm a
    rw [mul_smul_comm,smul_mul_assoc] at he
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr ht) he)
  cT := t^2 * V.cT
  trace_orth a b := by
    rw [smul_mul_assoc,mul_smul_comm,ntr_smul,ntr_smul,V.trace_orth]
    split <;> push_cast <;> ring

lemma spin (V : Rep G (Fin d)) (a : Fin N) :
    (representation V ht).T a = (t:ℂ) • V.T a := rfl

lemma act (V : Rep G (Fin d)) (x : Fin N → ℝ) :
    (representation V ht).act x = (t:ℂ) • V.act x := by
  rw [Rep.act,Rep.act,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [spin,smul_comm]

lemma observable (V : Rep G (Fin d)) (x : Fin N → ℝ) :
    (representation V ht).act (t⁻¹ • x) = V.act x := by
  rw [act,V.act_smul,Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht)]

lemma image (V : Rep G (Fin d)) : lieImage (representation V ht) = lieImage V := by
  have he (v : Fin N → ℂ) : (representation V ht).lc v = (t:ℂ) • V.lc v := by
    rw [Rep.lc_apply,Rep.lc_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [spin,smul_comm]
  ext Y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(t:ℂ) • v,by rw [map_smul,he]⟩
  rintro ⟨v,rfl⟩
  exact ⟨(t:ℂ)⁻¹ • v,by rw [he,map_smul,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht)]⟩

lemma coupled (V : Rep G (Fin d)) :
    coupling (representation V ht) = (t:ℂ)^2 • coupling V := by
  simp only [coupling,spin,smul_kronecker,kronecker_smul,smul_smul,pow_two,Finset.smul_sum]

lemma invariant {h : Two d} (hi : Invariant V h) : Invariant (representation V ht) h := by
  intro a
  rw [spin,smul_kronecker,kronecker_smul,← smul_add,mul_smul_comm,smul_mul_assoc,hi a]

lemma test {h : Two d} {σ : ℝ} {q : One d} (hx : Test V h σ q) :
    Test (representation V ht) h (t^2 * σ) q := by
  unfold Test at hx ⊢
  rw [coupled,ad_smul_left,map_smul,hx,smul_smul,Complex.ofReal_mul,Complex.ofReal_pow]

def setting (S : Setting N d) (ht : t ≠ 0) : Setting N d where
  𝔤 := algebra S.𝔤 ht
  V := representation S.V ht
  two_le := S.two_le
  h := S.h
  h_herm := S.h_herm
  h_inv := invariant ht (V:=S.V) S.h_inv
  h_swap := S.h_swap
  h_ne := S.h_ne

variable {I J : Type} [Fintype I] [Fintype J]

def basis (R : RootBasis V I J) (ht : t ≠ 0) : RootBasis (representation V ht) I J where
  H a := (t:ℂ) • R.H a
  E i := (t:ℂ) • R.E i
  N i j k := t * R.N i j k
  w a j := t * R.w a j
  anti i j k := by rw [R.anti i j,mul_neg]
  raise i j := by
    simp only [ad_smul_left,map_smul,R.raise,Finset.smul_sum,smul_smul,Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => by congr 1; ring
  mixed i j hij := by
    simp only [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,ad_smul_left,map_smul,
      R.mixed i j hij,Finset.smul_sum,smul_add,smul_smul,Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => by congr 2 <;> ring
  cartan a := by rw [image]; exact (lieImage V).smul_mem _ (R.cartan a)
  root i := by rw [image]; exact (lieImage V).smul_mem _ (R.root i)
  herm a := by rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,R.herm]
  abelian a b := by rw [ad_smul_left,map_smul,R.abelian,smul_zero,smul_zero]
  eig a i := by rw [ad_smul_left,map_smul,R.eig,Complex.ofReal_mul,mul_smul,smul_comm (R.w a i:ℂ)]
  nonzero i := by
    obtain ⟨a,ha⟩ := R.nonzero i
    exact ⟨a,mul_ne_zero ht ha⟩
  additive a i j k h := by
    have hn : t * R.N i j k ≠ 0 := h
    dsimp only
    rw [R.additive a i j k (right_ne_zero_of_mul hn),mul_add]
  dual_basis := by
    simp only [coupled,R.dual_basis,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      smul_kronecker,kronecker_smul,pow_two,smul_smul,smul_add,Finset.smul_sum]

lemma weight (R : RootBasis V I J) (j : J) :
    (basis R ht).rootWeight j = t • R.rootWeight j := rfl

lemma value (R : RootBasis V I J) (u : I → ℝ) (j : J) :
    (basis R ht).values u j = t * R.values u j := by
  change u ⬝ᵥ (t • R.rootWeight j) = t * (u ⬝ᵥ R.rootWeight j)
  rw [dotProduct_smul,smul_eq_mul]

lemma metric (R : RootBasis V I J) (i j : J) :
    (basis R ht).values ((basis R ht).rootWeight i) j =
      t^2 * (R.rootWeight i ⬝ᵥ R.rootWeight j) := by
  rw [weight,value,R.values_smul,← mul_assoc,pow_two]
  rfl

end Rescale

end Kpz.Yangian.RootConstruction

