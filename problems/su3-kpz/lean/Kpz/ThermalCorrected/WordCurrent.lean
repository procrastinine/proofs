import Kpz.ThermalCorrected.WordAverage

/-!
# The averaged current of the words

The current that is averaged over the words is close to the observable of the last stage of the induction over the blocks. The wave estimate for this observable bounds the current
in the state of all registers.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} [NeZero d]

/-- The current averaged over the words is close to the wave of any observables that are close to the exact averages. -/
theorem words_current (η ξ : Bond d) (S : Cartesian (One d)) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {R : Registers Ω ι} {e : ℕ} {γ : ℝ} (P : RegisterRows R d e γ) (V : Network HalfSpin.rows) {n r N : ℕ} {L : List (List ι)}, L.flatten.Nodup → (∀ T ∈ L, T ≠ []) →
      ∀ {W : Word L → Joint Ω d (n+1)}, (∀ w, OnSites (endsSites n m) (W w)) → (∀ w, ‖W w‖ ≤ B) → ∀ {c : ℕ → ℕ}, (∀ x < N, m+2*r+2 ≤ c x ∧ c x+2*r+4+m ≤ n+1) →
        ∀ (a : Fin 3) {Y : Fin N → Joint Ω d (n+1)} {ζ : ℝ}, (∀ x : Fin N, ‖Y x-exactAverage η ξ S β P V (component a) n r (c x) L‖ ≤ ζ) → ∀ k : ℝ,
          ‖∑ w, ((Word.weight L w : ℝ):ℂ)•turnBy (carry P V n L w)ᴴ (imagAverage (cutEnergy η Ω (W w)) β (plane k N fun x => siteHom Ω (Cfg d (n+1)) (flow ξ S (n+1) (c x) a)))-
            ∑ x : Fin N, ph k (x.val:ℤ)•Y x‖ ≤ N*(C*(1/q)^r+ζ) := by
  obtain ⟨C,hC,hw⟩ := words_average η ξ S β B m hq
  refine ⟨C,hC,fun {Ω ι} _ _ _ {R e γ} P V {n r N L} hL hne {W} hW hB {c} hc a {Y ζ} hY k => ?_⟩
  have h₁ := hw (Word.weight_nonneg L) (Word.weight_sum L hne) (fun w => mul_eq_one_comm.mp (carry_unit P V n hL w)) hW hB hc a k
  have h₂ (x : ℕ) : ∑ w, ((Word.weight L w : ℝ):ℂ)•turnBy (carry P V n L w)ᴴ (imagAverage (siteHom Ω (Cfg d (n+1)) (bondEnergy η (around n (c x) r))) β (siteHom Ω (Cfg d (n+1)) (flow ξ S (n+1) (c x) a))) =
      exactAverage η ξ S β P V (component a) n r (c x) L := by
    rw [exactAverage_words P V η ξ S β (component a) n r (c x) hL,component_flow]
  simp only [h₂] at h₁
  have h₃ : ‖plane k N (fun x => exactAverage η ξ S β P V (component a) n r (c x) L)-∑ x : Fin N, ph k (x.val:ℤ)•Y x‖ ≤ N*ζ := by
    rw [plane,Finset.sum_range,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => ?_).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
    rw [← smul_sub,norm_smul,norm_ph,one_mul,norm_sub_rev]
    exact hY x
  rw [← sub_add_sub_cancel _ (plane k N fun x => exactAverage η ξ S β P V (component a) n r (c x) L)]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end Kpz.ThermalCorrected
