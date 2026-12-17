import Kpz.Yangian.TorusDatum
import Kpz.Yangian.HighestSupport
import Kpz.Yangian.HighestSlice

/-!
# Integrality of the site labels

The first vanishing power of each lowering operator determines the
corresponding Dynkin label. Pairing with every positive root then
amounts to adding the labels with the simple-root multiplicities.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent
open scoped ComplexOrder

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}

lemma lower_power (hv : R.HasWeight v ν) (i : J) (k : ℕ) :
    R.HasWeight (R.F i ^ k * v) (ν - (k:ℝ) • R.rootWeight i) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ,add_smul,one_smul,← sub_sub]
    exact ih.lower i

lemma raising_factor [Nonempty J] (fr : RootFrame R ρ) (hv : R.HasWeight v ν)
    (i : J) (hi : R.E i * v = 0) (k : ℕ) :
    R.E i * (R.F i ^ (k+1) * v) =
      ((((k:ℝ)+1) * (R.values ν i - (k:ℝ) * (R.values (R.rootWeight i) i / 2)):ℝ):ℂ)
        • (R.F i ^ k * v) := by
  have h (k : ℕ) : R.E i * (R.F i ^ (k+1) * v) =
      (((R.values ν i - (k:ℝ) * R.values (R.rootWeight i) i):ℝ):ℂ) • (R.F i ^ k * v)
        + R.F i * (R.E i * (R.F i ^ k * v)) := by
    have hb : R.E i * R.F i - R.F i * R.E i = _ := fr.coroot i
    have he : (∑ a, R.rootWeight i a * (ν - (k:ℝ) • R.rootWeight i) a) =
        R.values ν i - (k:ℝ) * R.values (R.rootWeight i) i := by
      change R.rootWeight i ⬝ᵥ (ν - (k:ℝ) • R.rootWeight i) = _
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm _ ν]
      rfl
    rw [pow_succ',mul_assoc,← mul_assoc,sub_eq_iff_eq_add.mp hb,add_mul,
      (lower_power hv i k).linear,he,mul_assoc]
  induction k with
  | zero => simp only [h 0,pow_zero,one_mul,hi,mul_zero,add_zero,Nat.cast_zero,zero_mul,
      sub_zero,zero_add]
  | succ k ih =>
    rw [h (k+1),ih,mul_smul_comm,← mul_assoc,← pow_succ',← add_smul]
    congr 1
    push_cast
    ring

lemma root_label [NeZero d] [Nonempty J] (fr : RootFrame R ρ)
    (hv : R.HasWeight v ν) (hn : v ≠ 0) (i : J) (hi : R.E i * v = 0) :
    ∃ m : ℕ, R.values ν i = (m:ℝ) * (R.values (R.rootWeight i) i / 2) := by
  obtain ⟨a,ha⟩ := R.nonzero i
  have hp := abs_pos.mpr ha
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * Real.sqrt ((N:ℝ)*V.cT) / |R.w a i|)
  have hz := PowerWords.vanishes R a i (K:=K)
    (mul_nonneg (Nat.cast_nonneg _) fr.positive.le) ((div_lt_iff₀ hp).mp hK)
  let F (k : ℕ) := R.F i ^ k * v
  have hx : ∃ k, F k = 0 := ⟨K, by simp [F,hz]⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hx ≠ 0 from by
    intro e
    have h := Nat.find_spec hx
    rw [e] at h
    exact hn (by simpa [F] using h))
  have h0 := Nat.find_spec hx
  rw [hk] at h0
  have hne : F k ≠ 0 := Nat.find_min hx (by omega)
  have h := raising_factor fr hv i hi k
  rw [show R.F i ^ (k+1) * v = 0 from h0,mul_zero] at h
  have he := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right hne)
  exact ⟨k, sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))⟩

lemma site_labels [NeZero d] (fr : RootFrame R ρ) (D : SimpleRoots R K)
    (hx : R.HighestColumn ν x) :
    ∃ (f : K → ℕ) (H : D.HighestWeight f (x*xᴴ)), H.ν = ν := by
  have : Nonempty J := ⟨D.θ⟩
  have hx' : x*xᴴ ≠ 0 := fun e => hx.nonzero (Matrix.self_mul_conjTranspose_eq_zero.mp e)
  have hv : R.HasWeight (x*xᴴ) ν := fun a => by
    rw [← Matrix.mul_assoc,hx.cartan,Matrix.smul_mul]
  choose f hf using fun a => root_label fr hv hx' (D.α a) (hx.outer.annihilated _)
  refine ⟨f,⟨ν,hv,hx',hx.outer.annihilated,?_⟩,rfl⟩
  intro i
  change ν ⬝ᵥ R.rootWeight i = _
  rw [D.coordinates i,dotProduct_sum,SimpleRoots.pairing]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct_smul,smul_eq_mul,mul_comm]
  exact congrArg (fun z : ℝ => z * (D.m a i:ℝ)) (hf a)

end Kpz.Yangian.RootConstruction

