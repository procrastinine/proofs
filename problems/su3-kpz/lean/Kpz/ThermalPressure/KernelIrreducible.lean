import Kpz.ThermalPressure.KernelVisible
import Kpz.ThermalPressure.KernelBound
import Kpz.ThermalDefect.ChannelRigidity

/-!
# Two coupled registers are irreducible in the strip

For two registers at rapidities `w` and `z` the level-one charge is the sum
of the two spins, weighted by the rapidities, and a term that depends on
their order. In the decomposition of the two registers into irreducible
components, this charge connects two components with a coefficient that
vanishes only if their Casimir energies are closer than the smallest
possible gap. If the difference of the rapidities has imaginary part below
one, then a matrix that commutes with the total spin and with the charge is
therefore a scalar.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalState.Fusion Kpz.ThermalDefect Kpz.Profile.Cut
open Kpz.ThermalRegister (Intertwines)
open scoped Kronecker ComplexOrder

namespace Kpz.Yangian

section
variable {N : ℕ} {G : LieAlg N} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {A D B E : Fin N → Mat ι} {U : Mat ι}

lemma BlockExchange.map (h : BlockExchange G A D B E U) (φ : Mat ι →ₐ[ℂ] Mat κ) :
    BlockExchange G (fun a => φ (A a)) (fun a => φ (D a)) (fun a => φ (B a))
      (fun a => φ (E a)) (φ U) := by
  constructor
  · intro a
    rw [← map_add]
    exact (h.spin a).map φ
  · intro a
    have := congrArg φ (h.order a)
    simpa only [map_mul,map_add,map_sub,twist_map] using this

/-- Conjugation by a matrix with a given inverse. -/
def similarity {L D : Mat ι} (h : L * D = 1) (h' : D * L = 1) : Mat ι →ₐ[ℂ] Mat ι :=
  AlgHom.ofLinearMap ((LinearMap.mulLeft ℂ L).comp (LinearMap.mulRight ℂ D))
    (by simp [h]) (fun X Y => by
      simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply]
      calc
        _ = L * X * (D * L) * Y * D := by rw [h',Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc])

@[simp] lemma similarity_apply {L D : Mat ι} (h : L * D = 1) (h' : D * L = 1) (X : Mat ι) :
    similarity h h' X = L * X * D := by
  simp [similarity,Matrix.mul_assoc]

end

section
variable {N : ℕ} {G : LieAlg N} {ι κ : Type} {J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype J] {A : Rep G ι} {B : Rep G κ} (S : PairSpectrum A B J)

/-- The components connected by the spin difference have Casimir gaps at least two. -/
def PairSpectrum.Apart : Prop :=
  ∀ j k, |S.x j - S.x k| < 2 → ∀ a, S.P j * pairY A B a * S.P k = 0

variable {S}

theorem PairSpectrum.Apart.scalar (hS : S.Apart) {δ : ℂ} (hd : |δ.im| < 1/2) {M : PairM ι κ}
    (ht : ∀ a, Commute M (siteL A a + siteR B a))
    (hj : ∀ a, Commute M (δ • pairY A B a + twist G (siteL A) (siteR B) a)) :
    ∃ c : ℂ, M = c • 1 := by
  have hx : Commute M (pairX A B) := Kpz.ThermalRegister.commute_coupling ht
  have hy (a : Fin N) : M * pairY A B a = pairY A B a * M := by
    apply S.blocks_ext
    intro j k
    set Y := pairY A B a
    have hb (j k : J) (hjk : S.x j ≠ S.x k) : S.P j * M * S.P k = 0 := by
      have h₁ : S.P j * (M * pairX A B) * S.P k = S.P j * (pairX A B * M) * S.P k := by rw [hx.eq]
      rw [← Matrix.mul_assoc (S.P j) (pairX A B),S.eig_left,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (S.P k),
        S.eig,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul] at h₁
      have h₂ : ((S.x k:ℂ) - S.x j) • (S.P j * M * S.P k) = 0 := by rw [sub_smul,h₁,sub_self]
      exact (smul_eq_zero.mp h₂).resolve_left
        (sub_ne_zero.mpr (by exact_mod_cast hjk.symm))
    by_cases hf : δ - Complex.I/4 * ((S.x j:ℂ) - S.x k) = 0
    · have hc : |S.x j - S.x k| < 2 := by
        have he := congrArg Complex.im (sub_eq_zero.mp hf)
        have hi : (Complex.I/4 * ((S.x j:ℂ) - S.x k)).im = (S.x j - S.x k)/4 := by
          rw [← Complex.ofReal_sub,show Complex.I/4 * ((S.x j - S.x k:ℝ):ℂ) =
            (((S.x j - S.x k)/4:ℝ):ℂ) * Complex.I by push_cast; ring]
          simp
        rw [hi] at he
        have : S.x j - S.x k = 4 * δ.im := by linarith
        rw [this,abs_mul]; norm_num; linarith
      have h₁ : S.P j * (M * Y) * S.P k = 0 := by
        have : S.P j * (M * Y) * S.P k = ∑ l, (S.P j * M * S.P l) * (S.P l * Y * S.P k) := by
          calc
            _ = S.P j * M * (∑ l, S.P l) * Y * S.P k := by
              rw [S.complete,Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by
              simp only [mul_sum,sum_mul]
              refine sum_congr rfl fun l _ => ?_
              nth_rw 1 [← S.idem l]
              simp only [Matrix.mul_assoc]
        rw [this]
        refine sum_eq_zero fun l _ => ?_
        by_cases hl : S.x j = S.x l
        · rw [hS l k (by rwa [← hl]) a,Matrix.mul_zero]
        · rw [hb j l hl,Matrix.zero_mul]
      have h₂ : S.P j * (Y * M) * S.P k = 0 := by
        have : S.P j * (Y * M) * S.P k = ∑ l, (S.P j * Y * S.P l) * (S.P l * M * S.P k) := by
          calc
            _ = S.P j * Y * (∑ l, S.P l) * M * S.P k := by
              rw [S.complete,Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by
              simp only [mul_sum,sum_mul]
              refine sum_congr rfl fun l _ => ?_
              nth_rw 1 [← S.idem l]
              simp only [Matrix.mul_assoc]
        rw [this]
        refine sum_eq_zero fun l _ => ?_
        by_cases hl : S.x l = S.x k
        · rw [hS j l (by rwa [hl]) a,Matrix.zero_mul]
        · rw [hb l k hl,Matrix.mul_zero]
      rw [h₁,h₂]
    · let F := M * Y - Y * M
      have hF : δ • F + (-Complex.I/4) • (pairX A B * F - F * pairX A B) = 0 := by
        have he := sub_eq_zero.mpr (hj a).eq
        rw [← twist_pair,ad_apply] at he
        have hq : M * (pairX A B * Y) = pairX A B * (M * Y) := by
          rw [← Matrix.mul_assoc,hx.eq,Matrix.mul_assoc]
        have hq' : (Y * pairX A B) * M = Y * M * pairX A B := by
          rw [Matrix.mul_assoc,← hx.eq,Matrix.mul_assoc]
        have hq'' : M * (Y * pairX A B) = M * Y * pairX A B := (Matrix.mul_assoc _ _ _).symm
        have hq₃ : (pairX A B * Y) * M = pairX A B * (Y * M) := Matrix.mul_assoc _ _ _
        change M * (δ • Y + (-Complex.I/4) • (pairX A B * Y - Y * pairX A B)) -
          (δ • Y + (-Complex.I/4) • (pairX A B * Y - Y * pairX A B)) * M = 0 at he
        rw [← he]
        simp only [F,mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hq,hq',hq'',hq₃]
        module
      have hG := congrArg (fun Z => S.P j * Z * S.P k) hF
      have hl : S.P j * (pairX A B * F) * S.P k = (S.x j:ℂ) • (S.P j * F * S.P k) := by
        rw [← Matrix.mul_assoc,S.eig_left,Matrix.smul_mul,Matrix.smul_mul]
      have hr : S.P j * (F * pairX A B) * S.P k = (S.x k:ℂ) • (S.P j * F * S.P k) := by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc _ _ (S.P k),S.eig,Matrix.mul_smul]
      simp only [mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hl,hr,mul_zero,
        zero_mul] at hG
      have hG' : (δ - Complex.I/4 * ((S.x j:ℂ) - S.x k)) • (S.P j * F * S.P k) = 0 := by
        rw [← hG]; module
      have hh := (smul_eq_zero.mp hG').resolve_left hf
      simp only [F,mul_sub,sub_mul] at hh
      exact sub_eq_zero.mp hh
  have hl (a : Fin N) : M * siteL A a = siteL A a * M := by
    have h₁ := (ht a).eq
    have h₂ := hy a
    rw [pairY] at h₂
    have h₃ : (2:ℂ) • (M * siteL A a - siteL A a * M) = 0 := by
      have e₁ := sub_eq_zero.mpr h₁
      have e₂ := sub_eq_zero.mpr h₂
      rw [← add_zero (0:PairM ι κ)]
      nth_rw 1 [← e₁]
      rw [← e₂]
      simp only [mul_add,add_mul,mul_sub,sub_mul]
      module
    exact sub_eq_zero.mp ((smul_eq_zero.mp h₃).resolve_left two_ne_zero)
  refine pair_commutant A B M hl fun a => ?_
  have h₁ := (ht a).eq
  rw [mul_add,add_mul,hl a] at h₁
  exact add_left_cancel h₁

end
end Kpz.Yangian

namespace Kpz.ThermalPressure.Kernel

section
variable {N : ℕ} {G : LieAlg N} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {A : LaxFamily.Rep G ι} {B : LaxFamily.Rep G κ}
  {J I : Type*} [Fintype J] [Fintype I]

lemma component_gap {S : PairSpectrum A B J} {C : Coordinates J I} (h : C.Matches S)
    (hp : Phases C) {j k : J} (he : S.graph.Adj j k) : 2 ≤ |S.x j - S.x k| := by
  have hu {j k : J} {i : I} (hs : UnitStep (C.pos j) (C.pos k) i) : 2 ≤ |S.x j - S.x k| := by
    obtain ⟨n,hn,hd⟩ := hp j i (C.pos k i) (by rw [hs.1]; exact Nat.lt_succ_self _)
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [h.forward hs,hd,abs_neg,abs_of_nonneg (by linarith)]
    exact hn'
  obtain ⟨i,hi|hi⟩ := h.step he
  · exact hu hi
  · rw [abs_sub_comm]; exact hu hi

lemma swap_difference (A : LaxFamily.Rep G ι) (a : Fin N) :
    swapM * pairY A A a * swapM = -pairY A A a := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  rw [mul_swapM_apply,swapM_mul_apply]
  simp only [pairY,siteL,siteR,Matrix.sub_apply,Matrix.neg_apply,kronecker_apply]
  ring

/-- Two equal registers, whose exchange at zero is the swap. -/
theorem equal_apart {S : PairSpectrum A A J} {C : Coordinates J I} (h : C.Matches S)
    (hp : Phases C) (hz : spectralGate S C 0 = swapM) : S.Apart := by
  intro j k hjk a
  by_cases he : j = k
  · subst he
    have hr : S.P j * swapM = rawComplex C 0 j • S.P j := by rw [← hz]; exact S.op_left _ j
    have hl : swapM * S.P j = rawComplex C 0 j • S.P j := by rw [← hz]; exact S.op_right _ j
    have hs : rawComplex C 0 j * rawComplex C 0 j = 1 := by
      have hq : S.P j * swapM * swapM = S.P j := by
        rw [Matrix.mul_assoc,swapM_mul_swapM,Matrix.mul_one]
      rw [hr,Matrix.smul_mul,hr,smul_smul] at hq
      exact smul_left_injective ℂ (S.nonzero j) (by simpa using hq)
    have hn : S.P j * pairY A A a * S.P j = -(S.P j * pairY A A a * S.P j) := by
      calc
        _ = (rawComplex C 0 j * rawComplex C 0 j) • (S.P j * pairY A A a * S.P j) := by
          rw [hs,one_smul]
        _ = (S.P j * swapM) * pairY A A a * (swapM * S.P j) := by
          rw [hr,hl]
          simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        _ = S.P j * (swapM * pairY A A a * swapM) * S.P j := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [swap_difference,Matrix.mul_neg,Matrix.neg_mul]
    have h₂ : (2:ℂ) • (S.P j * pairY A A a * S.P j) = 0 := by
      rw [two_smul]; nth_rw 1 [hn]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero
  by_contra hc
  exact absurd (component_gap h hp ⟨he,a,hc⟩) (not_le.mpr hjk)

end

end Kpz.ThermalPressure.Kernel
