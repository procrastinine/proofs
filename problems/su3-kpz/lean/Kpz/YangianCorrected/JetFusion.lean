import Kpz.YangianCorrected.JetShift
import Kpz.YangianCorrected.UnitaryFusion

/-!
# Formal fusion and compression

Every coefficient of the shifted doublet product is a finite sum.
Thus we may compute a single series before choosing a truncation
order and can pass all identities through any retained order to
the analytic matrices.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Asymptotics Topology Filter Finset
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]

namespace Jet
open PowerSeries

variable {s m k : ℕ}

def doublet (s : ℕ) (c : ℂ) (M : ℕ → A) : PowerSeries A :=
  PowerSeries.mk fun n => ∑ j ∈ range (n+1), coeff n (argument s c ^ j) • M j

theorem argument_zero (s : ℕ) (c : ℂ) {i j : ℕ} (h : i < j) :
    coeff i (argument s c ^ j) = 0 := by
  unfold argument
  rw [mul_pow,coeff_X_pow_mul']
  simp [h.not_ge]

theorem jet_doublet (hs : 0 < s) (c : ℂ) (M : ℕ → A) (hm : m ≤ k) :
    Jet m (fun z => Doublet.trunc M k (Doublet.shifted s c z)) (doublet s c M) := by
  have hu := Jet.sum (f:=fun j z => Doublet.shifted s c z ^ j • M j)
    (P:=fun j => times (argument s c ^ j) (M j)) (range (k+1))
    (fun j _ => ((shifted hs c m).pow j).times_const (M j))
  apply hu.congr
  intro i hi
  simp only [doublet,coeff_mk,map_sum,times]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro j _ hj
  rw [argument_zero s c (by have := mem_range.not.mp hj; omega : i < j),zero_smul]

def productSeries (M : Fin s → ℕ → A) (c : Fin s → ℂ) :=
  ((List.finRange s).map fun i => doublet s (c i) (M i)).prod

def compressed (κ : A →L[ℂ] B) (M : Fin s → ℕ → A) (c : Fin s → ℂ) : PowerSeries B :=
  PowerSeries.mk fun n => κ (coeff n (productSeries M c))

theorem fusion (hs : 0 < s) (κ : A →L[ℂ] B) (M : Fin s → ℕ → A)
    (c : Fin s → ℂ) (hm : m ≤ k) :
    Jet m (κ ∘ Doublet.fuse M c k) (compressed κ M c) :=
  (Jet.product (f:=fun i z => Doublet.trunc (M i) k (Doublet.shifted s (c i) z))
    (P:=fun i => doublet s (c i) (M i)) (List.finRange s)
    (fun i => jet_doublet hs (c i) (M i) hm)).map κ

/-- A finite-order product identity suffices, even when the full formal
series is not convergent on any open disc. -/
theorem formal_cancel {f g : ℂ → A} {P Q : PowerSeries A}
    (hf : Jet m f P) (hg : Jet m g Q)
    (he : ∀ i ≤ m, coeff i P = coeff i Q) :
    (fun z => f z - g z) =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ m) := (hf.congr he).cancel hg

variable [StarRing B] [NormedStarGroup B] [StarModule ℂ B]

theorem inverse_agreement (hs : 0 < s) (κ : A →L[ℂ] B) (M : Fin s → ℕ → A)
    (c : Fin s → ℂ) (hm : m ≤ k)
    (he : ∀ i ≤ m, coeff i (reflected (compressed κ M c) * compressed κ M c) =
      coeff i 1) :
    (fun z => Polar.delta (Doublet.reflected (κ ∘ Doublet.fuse M c k) z))
      =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ m) := by
  have h := fusion hs κ M c hm
  exact formal_cancel (h.star_flip.mul h) Jet.one he

variable {f g : ℂ → A} {P : PowerSeries A}

theorem replace (h : Jet m f P) (hg : ContinuousAt g 0)
    (he : (fun z => g z - f z) =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ m)) : Jet m g P := by
  exact ⟨hg,by simpa only [sub_add_sub_cancel] using he.add h.2⟩

theorem restrict (h : Jet m f P) (hk : k ≤ m) : Jet k f P := by
  have ha : (fun z => jetSum m P z - jetSum k P z) =o[𝓝 0] (fun z : ℂ => ‖z‖^k) := by
    have he : ∀ i < k+1, (PowerSeries.trunc (m+1) P - PowerSeries.trunc (k+1) P).coeff i = 0 := by
      intro i hi
      rw [Polynomial.coeff_sub,coeff_trunc,coeff_trunc,ite_eq_left hi,
        ite_eq_left (by omega : i < m+1),sub_self]
    simpa only [map_sub,ev_jetSum] using vanish he
  have hb : (fun z : ℂ => ‖z‖^m) =O[𝓝 0] (fun z : ℂ => ‖z‖^k) := by
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_of_le_one (norm_nonneg _) hz.le hk
  exact ⟨h.1,by simpa only [sub_add_sub_cancel] using (h.2.trans_isBigO hb).add ha⟩

theorem initial (h : Jet m f P) : f 0 = coeff 0 P := by
  have hv := (h.restrict (Nat.zero_le _)).2
  simp only [jetSum,Doublet.trunc,Nat.zero_add,sum_range_one,pow_zero,one_smul] at hv
  exact sub_eq_zero.mp (tendsto_nhds_unique (h.1.tendsto.sub_const _)
    ((isLittleO_one_iff ℝ).mp hv))

variable [NormOneClass A] [NormOneClass B] [CompleteSpace B] [IsDedekindFiniteMonoid B]

theorem normalized_fusion {M : Fin s → ℕ → A} {c : Fin s → ℂ} {p : ℕ} {D R : ℝ}
    {κ : A →L[ℂ] B} (h : Doublet.Controlled M c (Doublet.order p s) D R)
    (hk : ‖κ‖ ≤ 1) (h₁ : κ 1 = 1)
    (he : reflected (compressed κ M c) * compressed κ M c = 1)
    (hs : 2 * (Real.exp (4*D)^2 + 1) ≤ (s:ℝ)^p) :
    let U := Doublet.polished κ M c p
    DifferentiableOn ℂ U (Metric.ball 0 (1/2)) ∧
      (∀ x : ℝ, |x| ≤ 1/2 → star (U x) * U x = 1 ∧ U x * star (U x) = 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖U z - κ (Doublet.fuse M c (Doublet.order p s) z)‖ ≤
        2 * Real.exp (4*D) * (Real.exp (4*D)^2 + 1) / (s:ℝ)^p) ∧
      Jet (Doublet.order p s) U (compressed κ M c) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ T : B, Commute T (κ (Doublet.fuse M c (Doublet.order p s) z)) →
        Commute T (star (κ (Doublet.fuse M c (Doublet.order p s) (star z)))) → Commute T (U z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖Polar.delta (Doublet.reflected
        (κ ∘ Doublet.fuse M c (Doublet.order p s)) z)‖ ≤ 1/2) := by
  have hj := inverse_agreement h.size κ M c (le_refl (Doublet.order p s))
    (fun _ _ => by rw [he])
  obtain ⟨hd,hu,hb,ho,hc⟩ := h.unitary_fusion hk h₁ hj hs
  refine ⟨hd,hu,hb,?_,hc⟩
  exact (fusion h.size κ M c le_rfl).replace (hd.continuousOn.continuousAt
    (Metric.ball_mem_nhds _ (by norm_num))) ho

end Jet
end Kpz.Yangian.Corrected
