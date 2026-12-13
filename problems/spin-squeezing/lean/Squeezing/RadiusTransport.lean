module

public import Squeezing.RadiusMask
public import Squeezing.DiffuseObservation

@[expose] public section

/-!
# Comparing two Heisenberg evolutions on different volumes
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Velocity DiffuseSpin
variable {n : ℕ} {e : Fin n ↪ Fin N}

/-- A local weighted sum and its exact image under an inclusion of sites. -/
structure Linked (e : Fin n ↪ Fin N) (a : Fin N → ℝ) (b : Fin n → ℝ) : Prop where
  map : ∀ {E : Type} [AddCommMonoid E] [Module ℂ E] (f : Fin N → E),
    ∑ i, (a i:ℂ) • f i = ∑ i, (b i:ℂ) • f (e i)

theorem Linked.refl (a : Fin N → ℝ) : Linked (Function.Embedding.refl _) a a :=
  ⟨fun _ => rfl⟩

theorem Linked.mul {Q R : Mat N} {q r : Mat n} {i : Fin n}
    (h : Linked e (Q (e i)) (q i)) (h' : ∀ j, q i j ≠ 0 → Linked e (R (e j)) (r j)) :
    Linked e ((Q * R) (e i)) ((q * r) i) := by
  constructor
  intro E _ _ f
  simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun j k => (q i k:ℂ) • (r k j:ℂ) • f (e j))]
  simp only [← Finset.smul_sum]
  rw [h.map (fun k => ∑ j, (R k j:ℂ) • f j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : q i j = 0
  · simp [hj]
  rw [(h' j hj).map f]

/-- A contraction relating two Hilbert spaces and their evolutions. -/
structure Transfer (n N : ℕ) where
  large : Op N
  small : Op n
  large_sym : large.toLinearMap.IsSymmetric
  small_sym : small.toLinearMap.IsSymmetric
  map : Space n →L[ℂ] Space N
  bound : ∀ v, ‖map v‖ ≤ ‖v‖

namespace Transfer

def distance (p : Transfer n N) (L : Op N) (R : Op n) (v : Space n) (t : ℝ) : Space N :=
  translate p.large L t (p.map v) - p.map (translate p.small R t v)

def Close (p : Transfer n N) (t : ℝ) (L : Op N) (R : Op n) (a : ℝ) : Prop :=
  ∀ v : Space n, ‖p.distance L R v t‖ ≤ a * ‖v‖

variable {p : Transfer n N} {t a b : ℝ} {L L' : Op N} {R R' : Op n}

theorem Close.mono (h : p.Close t L R a) (hab : a ≤ b) : p.Close t L R b :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

theorem distance_add (p : Transfer n N) (L L' : Op N) (R R' : Op n) (v : Space n)
    (t : ℝ) : p.distance (L+L') (R+R') v t =
      p.distance L R v t + p.distance L' R' v t := by
  simp only [distance,translate_add,add_apply,map_add]
  abel

theorem Close.add (h : p.Close t L R a) (h' : p.Close t L' R' b) :
    p.Close t (L+L') (R+R') (a+b) := by
  intro v
  rw [distance_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h v) (h' v))

theorem Close.sub (h : p.Close t L R a) (h' : p.Close t L' R' b) :
    p.Close t (L-L') (R-R') (a+b) := by
  intro v
  have he : p.distance (L-L') (R-R') v t = p.distance L R v t - p.distance L' R' v t := by
    simp only [distance,translate_sub,sub_apply,map_sub]
    abel
  rw [he,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h v) (h' v))

theorem Close.smul (h : p.Close t L R a) (c : ℂ) :
    p.Close t (c • L) (c • R) (‖c‖*a) := by
  intro v
  have he : p.distance (c • L) (c • R) v t = c • p.distance L R v t := by
    simp only [distance,translate_smul,smul_apply,map_smul,smul_sub]
  rw [he,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)

theorem Close.neg (h : p.Close t L R a) : p.Close t (-L) (-R) a := by
  have hx := h.smul (-1)
  rw [scale_neg,scale_neg _ R,one_smul,one_smul,norm_neg,norm_one,one_mul] at hx
  exact hx

theorem Close.mul (h : p.Close t L R a) (h' : p.Close t L' R' b)
    (ha : 0 ≤ a) (hl : ‖L‖ ≤ 1) (hr : ‖R'‖ ≤ 1) :
    p.Close t (L*L') (R*R') (a+b) := by
  intro v
  have he : p.distance (L*L') (R*R') v t =
      p.distance L R (translate p.small R' t v) t +
        translate p.large L t (p.distance L' R' v t) := by
    simp only [distance,translate_mul p.large_sym,translate_mul p.small_sym,
      mul_apply_eq_comp,map_sub]
    abel
  have hx := (translate p.small R' t).le_of_opNorm_le
    ((translate_norm p.small_sym).trans hr) v
  have hy := (translate p.large L t).le_of_opNorm_le
    ((translate_norm p.large_sym).trans hl) (p.distance L' R' v t)
  rw [one_mul] at hx hy
  rw [he,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((h _).trans
    (mul_le_mul_of_nonneg_left hx ha)) (hy.trans (h' v)))

theorem sum_close {ι : Type} (s : Finset ι) (f : ι → Op N) (g : ι → Op n) (c : ι → ℝ)
    (h : ∀ i ∈ s, p.Close t (f i) (g i) (c i)) :
    p.Close t (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, c i) := by
  intro v
  have he : p.distance (∑ i ∈ s, f i) (∑ i ∈ s, g i) v t =
      ∑ i ∈ s, p.distance (f i) (g i) v t := by
    simp only [distance,translate,Finset.mul_sum,Finset.sum_mul,sum_apply,map_sum,
      Finset.sum_sub_distrib]
  rw [he,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi v)

theorem mix_close {A' : Mat n} {i : Fin n} (h : Linked e (A (e i)) (A' i))
    (hn : ∀ j, 0 ≤ A' i j) (hs : ∑ j, A' i j = 1)
    {f : Fin N → Op N} {g : Fin n → Op n}
    (hf : ∀ j, A' i j ≠ 0 → p.Close t (f (e j)) (g j) a) :
    p.Close t (mix A f (e i)) (mix A' g i) a := by
  rw [mix,h.map,mix]
  have he : (∑ j, A' i j * a) = a := by rw [←Finset.sum_mul,hs,one_mul]
  refine (sum_close Finset.univ _ _ (fun j => A' i j * a) ?_).mono he.le
  intro j _
  by_cases hj : A' i j = 0
  · intro v
    simp [hj,distance,translate]
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn j)] using
    (hf j hj).smul (A' i j:ℂ)


theorem distance_deriv (p : Transfer n N) (L : Op N) (R : Op n) (v : Space n) (t : ℝ) :
    HasDerivAt (p.distance L R v)
      (p.distance (torque p.large L) (torque p.small R) v t) t := by
  let a : Op N →L[ℝ] Space N := (ContinuousLinearMap.apply ℂ (Space N) (p.map v)).restrictScalars ℝ
  let b := (p.map.comp (ContinuousLinearMap.apply ℂ (Space n) v)).restrictScalars ℝ
  exact (a.hasFDerivAt.comp_hasDerivAt t (derivative_at p.large_sym L t)).sub
    (b.hasFDerivAt.comp_hasDerivAt t (derivative_at p.small_sym R t))

def envelope (c : ℝ) (m : ℕ) (s : ℝ) : ℝ := Real.exp (2*c*s)/2^m

theorem envelope_nonneg (c : ℝ) (m : ℕ) (s : ℝ) : 0 ≤ envelope c m s := by
  unfold envelope
  positivity

theorem envelope_deriv (c : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (envelope c (m+1)) (c * envelope c m s) s := by
  have hd := (((hasDerivAt_id' s).const_mul (2*c)).exp).div_const ((2:ℝ)^(m+1))
  rw [show c * envelope c m s = Real.exp (2*c*s)*(2*c*1)/2^(m+1) by
    rw [envelope,pow_succ]; ring]
  exact hd

theorem integrate {c : ℝ} {m : ℕ} (ht : 0 ≤ t)
    (h : ∀ v, L (p.map v) = p.map (R v))
    (h' : ∀ s, 0 ≤ s → p.Close s (torque p.large L) (torque p.small R) (c*envelope c m s)) :
    p.Close t L R (envelope c (m+1) t) := by
  intro v
  have hd := p.distance_deriv L R v
  have hb (s : ℝ) :
      HasDerivAt (fun x => envelope c (m+1) x * ‖v‖) (c*envelope c m s * ‖v‖) s :=
    (envelope_deriv c m s).mul_const _
  have h0 : ‖p.distance L R v 0‖ ≤ envelope c (m+1) 0 * ‖v‖ := by
    rw [distance,translate_zero,translate_zero,h,sub_self,norm_zero]
    exact mul_nonneg (envelope_nonneg _ _ _) (norm_nonneg _)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) h0 hb (fun s hs => h' s hs.1 v)
    (Set.right_mem_Icc.mpr ht)

end Transfer
end Squeezing.Radius
