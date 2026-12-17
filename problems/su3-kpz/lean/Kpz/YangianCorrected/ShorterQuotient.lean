import Kpz.YangianCorrected.AnalyticTrial

/-!
# Localization of a step quotient

Whenever one selected crossing parameter vanishes, the two quotients
to be compared have a common pair of right intervals. The remaining
left factors cancel to the chosen order. Separate applications of
Schwarz's lemma then recover the same accuracy at the physical values.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric
open Ring Metric

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

variable {ι : Type*} [DecidableEq ι] {p s : ℕ} {b : ℝ}

namespace Trial

variable {X Y U V W : Trial A ι p s b} {z : ℂ} {v : ι → ℂ}


def Common (X Y X' Y' : Trial A ι p s b) (v : ι → ℂ) : Prop :=
  ∃ U V W W' : Trial A ι p s b,
    X.expansion v = U.expansion v * W.expansion v ∧
    Y.expansion v = V.expansion v * W.expansion v ∧
    X'.expansion v = U.expansion v * W'.expansion v ∧
    Y'.expansion v = V.expansion v * W'.expansion v

theorem shorter {X' Y' : Trial A ι p s b}
    (hb : 0 < b) (hs : 1 < s) (S : Finset ι) (hc : S.card = 2*p)
    (hz : ‖z‖ ≤ b/2) (hcut : ∀ w, (∀ i, ‖w i‖ ≤ Real.sqrt s) →
      ∀ i ∈ S, w i = 0 → Common X Y X' Y' w)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖X.value v z * inverse (Y.value v z) - X'.value v z * inverse (Y'.value v z)‖
      ≤ (8 + 480 * p) / (s:ℝ)^p := by
  let F := fun w => X.value w z * inverse (Y.value w z) - X'.value w z * inverse (Y'.value w z)
  have h : ‖z‖ < b := by linarith
  have hr : 1 < Real.sqrt s := Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact_mod_cast hs)
  have hbnd (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ Real.sqrt s) : ‖F w‖ ≤ 8 :=
    (norm_sub_le ..).trans ((add_le_add (X.quotient_norm Y hw h)
      (X'.quotient_norm Y' hw h)).trans_eq (by norm_num))
  have he (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ Real.sqrt s) (i : ι) (hi : i ∈ S)
      (heq : w i = 0) : ‖F w‖ ≤ 120 / (s:ℝ)^p := by
    obtain ⟨U,V,W,W',h₁,h₂,h₃,h₄⟩ := hcut w hw i hi heq
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U.value w z * inverse (V.value w z)) _).trans ?_
    rw [norm_sub_rev (U.value w z * inverse (V.value w z))]
    exact (add_le_add (at_cut hb (by omega) hw hz h₁ h₂)
      (at_cut hb (by omega) hw hz h₃ h₄)).trans_eq (by ring)
  refine (Doublet.localization hr (by norm_num) (by positivity) hbnd
    (fun w hw i => (X.quotient_diff Y hw h i).sub (X'.quotient_diff Y' hw h i))
    S he (fun i => (hv i).trans hr.le) (fun i _ => hv i)).trans_eq ?_
  rw [hc,pow_mul,Real.sq_sqrt (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  ring

end Trial
end Kpz.Yangian.Corrected.Symmetric
