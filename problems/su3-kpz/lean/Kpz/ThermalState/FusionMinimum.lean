import Kpz.ThermalState.FusionExtension
import Kpz.ThermalState.FusionLattice
import Kpz.Profile.JetBoundary

/-!
# Strict positivity of the Hessian by propagation of minima
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


variable {F : Family d} {p b : Field d} {m : ℝ}

lemma exists_min (h : OnStrip F) (hd : Decays F) (i : RowIndex d) (x : ℝ)
    (hn : realPart F i x < 0) :
    ∃ j u, ∀ k y, realPart F j u ≤ realPart F k y := by
  obtain ⟨L,hL⟩ := hd (-(realPart F i x)) (neg_pos.mpr hn)
  obtain ⟨N,hN⟩ := exists_nat_gt L
  let r := |L|+|x|+1
  have hr : 0 ≤ r := by unfold r; positivity
  have ne : (Set.Icc (-r) r).Nonempty := ⟨0,neg_nonpos.mpr hr,hr⟩
  choose u hu hv using fun j =>
    isCompact_Icc.exists_isMinOn ne (h.continuous j).continuousOn
  let S := insert i ((Finset.univ (α:=Jet.Plane d)) ×ˢ Finset.range N)
  have hi : i ∈ S := Finset.mem_insert_self _ _
  obtain ⟨j,_,hj⟩ := S.exists_min_image (fun k => realPart F k (u k)) ⟨i,hi⟩
  have hx : x ∈ Set.Icc (-r) r := abs_le.mp (show |x| ≤ r by
    unfold r; linarith [abs_nonneg L])
  refine ⟨j,u j,fun k y => ?_⟩
  by_cases he : L ≤ width k + |y|
  · have hh := (Complex.abs_re_le_norm _).trans
      (hL k _ (inside_real y) (by simpa only [Complex.ofReal_re] using he))
    refine (hj i hi).trans ((hv i hx).trans ?_)
    change |realPart F k y| ≤ _ at hh
    linarith [neg_le_abs (realPart F k y)]
  have h₀ : (k.2:ℝ) < N := by unfold width at he; linarith [abs_nonneg y]
  have hk : k ∈ S := Finset.mem_insert_of_mem (Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_range.mpr (by exact_mod_cast h₀)⟩)
  refine (hj k hk).trans (hv k (abs_le.mp (show |y| ≤ r by
    unfold r; linarith [le_abs_self L,abs_nonneg x,width_pos k])))

lemma edge_min (h : OnStrip F) (i : RowIndex d) (x : ℝ)
    (hm : realPart F i x = m) (he : ∀ y, 2*m ≤ edgeValue F i y) (u : ℝ) :
    edgeValue F i u = 2*m := by
  have hc : Integrable (fun y => Jet.strip (x-y) * (2*m)) :=
    (Jet.shifted_integrable _).mul_const _
  let f := fun y => Jet.strip (x-y) * edgeValue F i y - Jet.strip (x-y) * (2*m)
  have hf : Continuous f := by
    have hs : Continuous (fun y : ℝ => Jet.strip (x-y)) :=
      Jet.Cauchy.strip_cont.comp (continuous_const.sub continuous_id)
    exact (hs.mul (h.edge_continuous _)).sub (hs.mul continuous_const)
  have hn : 0 ≤ f := fun y => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (he y) (Jet.strip_pos _).le)
  by_contra hne
  have hp := integral_pos_of_integrable_nonneg_ne_zero hf
    ((h.edge_integrable _ _).sub hc) hn (x:=u)
    (sub_ne_zero.mpr (mul_right_injective₀ (Jet.strip_pos (x-u)).ne' |>.ne hne))
  unfold f at hp
  rw [integral_sub (h.edge_integrable _ _) hc,integral_mul_const,Jet.shifted_integral] at hp
  rw [h.extend i,Jet.extend] at hm
  linarith

lemma driver_min {w : Field d} (hm : m ≤ 0) (hw : ∀ i u, m ≤ w i u)
    (hp : ∀ i u, p i u ∈ Set.Ioo (0:ℝ) 1) (hb : ∀ i u, 0 ≤ b i u)
    (i : RowIndex d) (u : ℝ) :
    2*m ≤ driver p w b i u ∧ (driver p w b i u = 2*m →
      horizontal w i u = 2*m ∧ vertical w i u = 2*m ∧ b i u = 0) := by
  have hx : 2*m ≤ horizontal w i u := lower_two hm hw _ (horizontal_card i) u
  have hy : 2*m ≤ vertical w i u := lower_two hm hw _ (vertical_card i) u
  have h₁ := (hp i u).1
  have h₂ := sub_pos.mpr (hp i u).2
  have hA := mul_le_mul_of_nonneg_left hx h₂.le
  have hB := mul_le_mul_of_nonneg_left hy h₁.le
  unfold driver
  refine ⟨by linarith [hb i u],fun he => ⟨?_,?_,by linarith [hb i u]⟩⟩
  · by_contra hh
    linarith [hb i u,mul_lt_mul_of_pos_left (hx.lt_of_ne (Ne.symm hh)) h₂]
  · by_contra hh
    linarith [hb i u,mul_lt_mul_of_pos_left (hy.lt_of_ne (Ne.symm hh)) h₁]

end Kpz.ThermalState.Fusion
