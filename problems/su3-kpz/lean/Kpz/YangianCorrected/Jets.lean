import Kpz.YangianCorrected.Schedule
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Formal coefficients and analytic jets

To compare a formal matrix identity with a product of analytic matrices
it is sufficient to agree through a finite order. The coefficients can
belong to a noncommutative algebra.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Asymptotics Topology Filter Finset
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]


def jetSum (m : ℕ) (P : PowerSeries A) (z : ℂ) :=
  Doublet.trunc (fun n => PowerSeries.coeff n P) m z

def Jet (m : ℕ) (f : ℂ → A) (P : PowerSeries A) :=
  ContinuousAt f 0 ∧ (fun z => f z - jetSum m P z) =o[𝓝 0] (fun z : ℂ => ‖z‖^m)

namespace Jet
variable {m : ℕ} {f g : ℂ → A} {P Q : PowerSeries A}

def ev (z : ℂ) : Polynomial A →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id A) (algebraMap ℂ A z)
    (fun x => (Algebra.commutes z x).symm)

theorem ev_sum (p : Polynomial A) (z : ℂ) :
    ev z p = ∑ i ∈ range (p.natDegree+1), z^i • p.coeff i := by
  change Polynomial.eval₂ (RingHom.id A) (algebraMap ℂ A z) p = _
  rw [Polynomial.eval₂_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [RingHom.id_apply,← map_pow,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem ev_continuous (p : Polynomial A) : Continuous (fun z => ev z p) := by
  simp_rw [ev_sum]
  fun_prop

theorem ev_jetSum (m : ℕ) (P : PowerSeries A) (z : ℂ) :
    ev z (PowerSeries.trunc (m+1) P) = jetSum m P z := by
  change Polynomial.eval₂ (RingHom.id A) (algebraMap ℂ A z) _ = _
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  unfold jetSum Doublet.trunc
  apply sum_congr rfl
  intro i _
  rw [RingHom.id_apply,← map_pow,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem jetSum_continuous (m : ℕ) (P : PowerSeries A) : Continuous (jetSum m P) := by
  simpa only [ev_jetSum] using ev_continuous (PowerSeries.trunc (m+1) P)

theorem vanish {p : Polynomial A} (h : ∀ i < m+1, p.coeff i = 0) :
    (fun z => ev z p) =o[𝓝 0] (fun z : ℂ => ‖z‖^m) := by
  obtain ⟨q,rfl⟩ := Polynomial.X_pow_dvd_iff.mpr h
  have ht := (isLittleO_pow_pow (𝕜:=ℂ) (Nat.lt_succ_self m)).smul_isBigO
    (isBigO_const_of_tendsto (ev_continuous q |>.tendsto 0) (one_ne_zero : (1:ℂ) ≠ 0))
  have he (z : ℂ) : ev z (Polynomial.X ^ (m+1) * q) = z^(m+1) • ev z q := by
    rw [map_mul]
    change Polynomial.eval₂ (RingHom.id A) (algebraMap ℂ A z) _ * _ = _
    rw [Polynomial.eval₂_X_pow, ← map_pow,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  simpa only [he,smul_eq_mul,mul_one,norm_pow] using ht.norm_right

theorem mul_error (m : ℕ) (P Q : PowerSeries A) :
    (fun z => jetSum m P z * jetSum m Q z - jetSum m (P*Q) z) =o[𝓝 0]
      (fun z : ℂ => ‖z‖^m) := by
  have he : ∀ i < m+1, (PowerSeries.trunc (m+1) P * PowerSeries.trunc (m+1) Q -
      PowerSeries.trunc (m+1) (P * Q)).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_sub,Polynomial.coeff_mul,PowerSeries.coeff_trunc,ite_eq_left hi,
      PowerSeries.coeff_mul,sub_eq_zero]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_antidiagonal.mp hj
    rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,
      ite_eq_left (by omega : j.1 < m+1),ite_eq_left (by omega : j.2 < m+1)]
  simpa only [map_sub,map_mul,ev_jetSum] using vanish he

theorem mul (hf : Jet m f P) (hg : Jet m g Q) : Jet m (fun z => f z * g z) (P*Q) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  have h₁ := hf.2.mul_isBigO
    (isBigO_const_of_tendsto hg.1.tendsto (one_ne_zero : (1:ℝ) ≠ 0))
  have h₂ := (isBigO_const_of_tendsto ((jetSum_continuous m P).tendsto 0)
    (one_ne_zero : (1:ℝ) ≠ 0)).mul_isLittleO hg.2
  simp only [one_mul,mul_one] at h₁ h₂
  have he (z : ℂ) :
      (f z - jetSum m P z) * g z + jetSum m P z * (g z - jetSum m Q z) +
        (jetSum m P z * jetSum m Q z - jetSum m (P * Q) z) =
      f z * g z - jetSum m (P * Q) z := by rw [sub_mul,mul_sub]; abel
  simpa only [he] using (h₁.add h₂).add (mul_error m P Q)

theorem add (hf : Jet m f P) (hg : Jet m g Q) : Jet m (fun z => f z + g z) (P+Q) := by
  refine ⟨hf.1.add hg.1,?_⟩
  have he (z : ℂ) : (f z - jetSum m P z) + (g z - jetSum m Q z) =
      f z + g z - jetSum m (P+Q) z := by
    simp only [← ev_jetSum,map_add]
    abel
  simpa only [he] using hf.2.add hg.2

theorem sub (hf : Jet m f P) (hg : Jet m g Q) : Jet m (fun z => f z - g z) (P-Q) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  have he (z : ℂ) : (f z - jetSum m P z) - (g z - jetSum m Q z) =
      f z - g z - jetSum m (P-Q) z := by
    simp only [← ev_jetSum,map_sub]
    abel
  simpa only [he] using hf.2.sub hg.2

theorem congr (hf : Jet m f P) (h : ∀ i, i ≤ m →
    PowerSeries.coeff i P = PowerSeries.coeff i Q) : Jet m f Q := by
  have hu : jetSum m P = jetSum m Q := by
    ext z
    unfold jetSum Doublet.trunc
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun y => z^i • y) (h i (by have := mem_range.mp hi; omega))
  exact ⟨hf.1,hu ▸ hf.2⟩

theorem cancel (hf : Jet m f P) (hg : Jet m g P) :
    (fun z => f z - g z) =o[𝓝 0] (fun z : ℂ => ‖z‖^m) := by
  simpa only [sub_sub_sub_cancel_right] using hf.2.sub hg.2

theorem const (x : A) : Jet m (fun _ => x) (PowerSeries.C x) := by
  refine ⟨continuousAt_const,?_⟩
  have he (z : ℂ) : jetSum m (PowerSeries.C x) z = x := by
    rw [← ev_jetSum,PowerSeries.trunc_C]
    exact Polynomial.eval₂_C ..
  simp only [he,sub_self]
  exact isLittleO_zero _ _

theorem zero : Jet m (fun _ => (0 : A)) 0 := by simpa using (const (m:=m) (0:A))

theorem one : Jet m (fun _ => (1 : A)) 1 := by simpa using (const (m:=m) (1:A))

theorem pow (hf : Jet m f P) (k : ℕ) : Jet m (fun z => f z ^ k) (P^k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (m:=m) (A:=A))
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem map (hf : Jet m f P) (L : A →L[ℂ] B) :
    Jet m (fun z => L (f z)) (PowerSeries.mk fun n => L (PowerSeries.coeff n P)) := by
  refine ⟨L.continuous.continuousAt.comp hf.1, IsBigO.trans_isLittleO ?_ hf.2⟩
  have he (z : ℂ) : jetSum m (PowerSeries.mk fun n => L (PowerSeries.coeff n P)) z =
      L (jetSum m P z) := by
    simp only [jetSum,Doublet.trunc,PowerSeries.coeff_mk,map_sum,map_smul]
  refine isBigO_iff.mpr ⟨‖L‖,.of_forall fun z => ?_⟩
  rw [he,← map_sub]
  exact L.le_opNorm _

variable [StarRing A] [NormedStarGroup A] [StarModule ℂ A]

def reflected {D : Type*} [Ring D] [StarRing D] (P : PowerSeries D) : PowerSeries D :=
  PowerSeries.mk fun n => star (PowerSeries.coeff n P)

theorem star_flip (hf : Jet m f P) :
    Jet m (fun z => star (f (star z))) (reflected P) := by
  have ht : Tendsto (fun z : ℂ => star z) (𝓝 0) (𝓝 0) :=
    (star_zero ℂ) ▸ (continuous_star.tendsto (0:ℂ))
  refine ⟨(hf.1.tendsto.comp ht).star,?_⟩
  have he (z : ℂ) : jetSum m (reflected P) z = star (jetSum m P (star z)) := by
    simp only [jetSum,Doublet.trunc,reflected,PowerSeries.coeff_mk,star_sum,star_smul,
      star_pow,star_star]
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [ht.eventually (hf.2.bound hε)] with z hz
  rw [he,← star_sub,norm_star]
  simpa only [norm_star] using hz

end Jet
end Kpz.Yangian.Corrected
