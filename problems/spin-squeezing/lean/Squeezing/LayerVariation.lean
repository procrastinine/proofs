module

public import Squeezing.LayerPartition

@[expose] public section

/-!
# Comparison of measured Gibbs weights in total variation

At a common inverse temperature tending to $\beta$, two forms whose
effective curvatures at $\beta$ agree have asymptotically identical
measured probabilities. No limit or sign on the exchange coupling is
needed for this part of the comparison.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

def distance (f g : ι → ℝ) := ∑ i, |f i-g i|

theorem distance_nonneg (f g : ι → ℝ) : 0 ≤ distance f g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem distance_symm (f g : ι → ℝ) : distance f g = distance g f :=
  Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)

theorem distance_triangle (f g h : ι → ℝ) : distance f h ≤ distance f g + distance g h := by
  rw [distance,distance,distance,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem distance_transition {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {f g h : (n : ℕ) → ι n → ℝ}
    (hf : Tendsto (fun n => distance (f n) (g n)) atTop (𝓝 0))
    (hh : Tendsto (fun n => distance (g n) (h n)) atTop (𝓝 0)) :
    Tendsto (fun n => distance (f n) (h n)) atTop (𝓝 0) := by
  have hu := hf.add hh
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => distance_nonneg _ _) (fun n => distance_triangle _ (g n) _)

theorem normalization [Nonempty ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    distance (fun i => f i/(∑ j, f j)) (fun i => g i/(∑ j, g j)) ≤
      2*distance f g / (∑ j, f j) := by
  let F := ∑ i, f i
  let G := ∑ i, g i
  have hF : 0 < F := Finset.sum_pos (fun _ _ => hf _) Finset.univ_nonempty
  have hG : 0 < G := Finset.sum_pos (fun _ _ => hg _) Finset.univ_nonempty
  have h₁ (i : ι) : |f i/F-g i/G| ≤ (|f i-g i| + g i/G * |G-F|)/F := by
    apply (abs_sub_le _ (g i/F) _).trans
    rw [←sub_div,abs_div,abs_of_pos hF]
    rw [show g i/F - g i/G = g i/G*(G-F)/F by field_simp,
      abs_div,abs_of_pos hF,abs_mul,abs_of_pos (div_pos (hg i) hG),add_div]
  have h₂ : |G-F| ≤ distance f g := by
    rw [abs_sub_comm]
    unfold F G
    rw [←Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h₁ i)).trans
  rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_div,
    show (∑ i, g i) = G from rfl,div_self hG.ne',one_mul]
  apply div_le_div_of_nonneg_right _ hF.le
  change distance f g + |G-F| ≤ _
  linarith

variable {n : ℕ} {α β κ c C : ℝ} {A : ℕ → ℝ}

def reference (n : ℕ) (u t : ℝ) (i : Index n) :=
  exchangeWeight u i * gaussian t (q i) / mass n u (gaussian t)

theorem temperature_band (hβ : 0 < β) (hA : Tendsto A atTop (𝓝 β)) :
    ∀ᶠ n in atTop, β/2 ≤ A n ∧ A n ≤ 2*β := by
  filter_upwards [hA.eventually (eventually_gt_nhds (half_lt_self hβ)),
    hA.eventually (eventually_lt_nhds (show β < 2*β by linarith))] with n hl hu
  exact ⟨hl.le,hu.le⟩

namespace Form

variable (F : Form)

theorem distance_bound (hn : 0 < n) (u κ : ℝ) (hc : 0 < c)
    (hl : c ≤ α) (hu : α ≤ C) (hβ : c ≤ β) :
    distance (F.measured n u κ α) (reference n u (F.theta κ β)) ≤
      2*F.error n κ c C α β * F.multiplier (F.rate c/2) C := by
  let t := F.theta κ β
  let g q := F.w n κ α 0*Thermal.gaussian t q
  let f i := exchangeWeight u i * F.w n κ α (q (n:=n) i)
  let r i := exchangeWeight u i * g (q (n:=n) i)
  have h₀ := F.w_pos n κ α 0
  have hg (q : ℝ) : 0 < g q := mul_pos h₀ (gaussian_pos _ _)
  have ref : reference n u t = (fun i => r i / ∑ j, r j) := by
    funext i
    change reference n u t i = exchangeWeight u i * g (q i) / mass n u g
    unfold reference g
    rw [mass_scalar,mul_left_comm (exchangeWeight u i) (F.w n κ α 0),
      mul_div_mul_left _ _ h₀.ne']
  rw [ref]
  have h1 (i : Index n) : 0 < f i := mul_pos (exchange_pos _ _) (F.w_pos _ _ _ _)
  have h2 (i : Index n) : 0 < r i := mul_pos (exchange_pos _ _) (hg _)
  apply (normalization h1 h2).trans
  have ht := F.dominated hn u κ (hc.trans_le hl) hu (half_pos (F.rate_pos hc))
    (F.error_nonneg hn κ hc (hc.trans_le (hl.trans hu)) α β)
    (f:=fun x => F.w n κ α x - g x) (F.approximate hn κ hc hl hu hβ)
  have he : distance f r = mass n u (fun x => |F.w n κ α x - g x|) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold f r
    rw [←mul_sub,abs_mul,abs_of_pos (exchange_pos u i)]
  rw [he,div_le_iff₀ (show 0 < ∑ i, f i from F.denominator_pos _ _ _ _)]
  change _ ≤ _ * F.denominator n u κ α
  linear_combination 2*ht

theorem distance_zero (U : ℕ → ℝ) (κ : ℝ) (hβ : 0 < β) (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => distance (F.measured n (U n) κ (A n))
      (reference n (U n) (F.theta κ β))) atTop (𝓝 0) := by
  have he := ((F.error_zero κ (β/2) (2*β) hβ hA).const_mul 2).mul_const
    (F.multiplier (F.rate (β/2)/2) (2*β))
  rw [mul_zero,zero_mul] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => distance_nonneg _ _
  filter_upwards [volume_large,temperature_band hβ hA] with n hn h
  exact F.distance_bound hn (U n) κ (half_pos hβ) h.1 h.2 (half_le_self hβ.le)

theorem common (G : Form) (U : ℕ → ℝ) (hβ : 0 < β) (hA : Tendsto A atTop (𝓝 β))
    (h : F.effective κ β = G.effective κ β) :
    Tendsto (fun n => distance (F.measured n (U n) κ (A n))
      (G.measured n (U n) κ (A n))) atTop (𝓝 0) := by
  apply distance_transition (F.distance_zero U κ hβ hA)
  rw [show F.theta κ β = G.theta κ β by rw [theta,theta,h]]
  simp_rw [distance_symm (reference _ _ _)]
  exact G.distance_zero U κ hβ hA

end Form
end Squeezing.Layer.Thermal
