import Kpz.ThermalCorrected.ReplyLimit
import Kpz.ThermalCorrected.MarkedBound
import Kpz.ThermalCorrected.StationaryKernel

/-!
# The pair of a current and a transported spin in the bulk of a chain

Far from both ends of a chain, the average of a current with the
transported spin at a later cut is a sum over all marked groups of cells.
The ends contribute only through a common factor.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow

namespace Renewal

variable {m : ℕ} {L : Law}

lemma survival_le (L : Law) (m : ℕ) : L.survival m ≤ 1 := by
  rw [Law.survival]
  exact sub_le_self _ (sum_nonneg fun j _ => (L.wpos j).le)

/-- A geometric factor is small unless the group is long. -/
lemma split_decay {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) {N K t l : ℕ} (hK : 0 < K) (hN : 2*K ≤ N)
    (ht : t ≤ l) : x^(N-t) ≤ x^K + ((l:ℝ)/K)^8 := by
  have hK₀ : (0:ℝ) < K := by exact_mod_cast hK
  by_cases h : t ≤ K
  · exact (pow_le_pow_of_le_one h₀ h₁ (by omega)).trans (le_add_of_nonneg_right (by positivity))
  · have h₂ : (1:ℝ) ≤ (l:ℝ)/K := by
      rw [le_div_iff₀ hK₀,one_mul]
      exact_mod_cast (by omega : K ≤ l)
    exact (pow_le_one₀ h₀ h₁).trans ((one_le_pow₀ h₂).trans
      (le_add_of_nonneg_left (pow_nonneg h₀ _)))

/-- Constant for the terms that the ends of a chain change. -/
def Cluster.Rates.bulkCost (R : Cluster.Rates L m) (ρ C : ℝ) : ℝ :=
  4*R.cutCost*(R.cutCost*ρ)*(C*(Margin.bound R 0 + Margin.bound R 8))

end Renewal

namespace SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j e s m δ δ₀ o K : ℕ} [NeZero d] {J C g : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}
  {G : Joint (SymIdx 2 s) d n} {M : Obs d 2}

/-- The mean of a marked response over the two orders of the product. -/
def meanMark (η : Bond d) (β : ℝ) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n)) (e : ℕ)
    (M : Obs d 2) (x : Margin m) : ℂ :=
  (marked η β W e M false x + marked η β W e M true x)/2

/-- The response at an integer distance, which vanishes near the mark. -/
def replyAt (Θ : Scale (Block.Z η β)) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n))
    (S : Cartesian (One d)) (e δ : ℕ) (D : ℤ) : ℂ :=
  if (e:ℤ) ≤ D then reply Θ W S e δ D.toNat else 0

/-- The sum over all marked groups for a current at i and a cut at j. -/
def bulkSum (Θ : Scale (Block.Z η β)) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n))
    (S : Cartesian (One d)) (e m δ : ℕ) (M : Obs d 2) (D : ℤ) : ℂ :=
  ∑' x : Margin m, (((law η β Θ).survival m*Margin.mass (law η β Θ) x : ℝ) : ℂ) *
    meanMark η β W e M x * replyAt Θ W S e δ (D+Margin.site x-Margin.size x)

/-- The pair averaged over the two orders of the product. -/
def meanPair (Θ : Scale (Block.Z η β)) (V : Steps (Joint (SymIdx 2 s) d n)) (S : Cartesian (One d))
    (e i j : ℕ) (M : Obs d 2) (G : Joint (SymIdx 2 s) d n) : ℂ :=
  (pairing Θ V j (measuredAt V S j e) G (sided s (padL d 0 n i 2 M) false) +
    pairing Θ V j (measuredAt V S j e) G (sided s (padL d 0 n i 2 M) true))/2

namespace Sweeps
variable (H : Sweeps W S e (J/s)) (hs : 0 < s) (hJ : 0 ≤ J) (R : Cluster.Rates (law η β Θ) m)
include H hs hJ

/-- Bound for the response at all distances. -/
lemma replyAt_bound (he : e ≤ δ) (D : ℤ) :
    ‖replyAt Θ W S e δ D‖ ≤ ((law η β Θ).c+(law η β Θ).K)*(6*(1+probeCost J ‖S 2‖ e)) := by
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hp := probeCost_nonneg (e:=e) hJ (norm_nonneg (S 2))
  rw [replyAt]
  split
  · next h => exact H.reply_bound hs hJ (by omega) he
  · rw [norm_zero]
    positivity

/-- The closed terms agree with the sum over all marked groups. -/
theorem main_value (hm : e ≤ m+1) (he : e ≤ δ₀) (hδ : δ₀ ≤ δ) (hij : i+e ≤ j) (hn : j+δ = n)
    (hoi : o ≤ i) (hG : Past o G) (hg : ‖G‖ ≤ g) (hK : 0 < K) (hK' : 2*K+m+o ≤ i)
    (hC₀ : 0 ≤ C) (hC : ∀ x : Margin m, ‖meanMark η β W e M x‖ ≤ Margin.envelope R x * C) :
    ‖(pairMain Θ (W n) i j e o m (measuredAt (W n) S j e) G (sided s (padL d 0 n i 2 M) false) +
        pairMain Θ (W n) i j e o m (measuredAt (W n) S j e) G
          (sided s (padL d 0 n i 2 M) true))/2 -
      endWeight η β Θ G n * bulkSum Θ W S e m δ₀ M ((j:ℤ)-i)‖ ≤
      R.bulkCost (6*(1+probeCost J ‖S 2‖ e)) C * g *
        (R.cutRate^K + R.cutRate^(δ₀-e) + 1/(K:ℝ)^8) := by
  classical
  obtain ⟨L,hL⟩ : ∃ L, L = law η β Θ := ⟨_,rfl⟩
  obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ = 6*(1+probeCost J ‖S 2‖ e) := ⟨_,rfl⟩
  have hp := probeCost_nonneg (e:=e) hJ (norm_nonneg (S 2))
  have hρ₀ : 0 ≤ ρ := by rw [hρ]; positivity
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hcc := cutCost_ge R
  have hcC : 0 ≤ R.cutCost := hc₀.trans hcc
  have hr₀ := (cutRate_pos R).le
  have hr₁ := (cutRate_lt R).le
  have hg₀ : 0 ≤ g := (norm_nonneg _).trans hg
  have hK₀ : (0:ℝ) < K := by exact_mod_cast hK
  have hv := (law η β Θ).survival_nonneg m
  have hv₁ := survival_le (law η β Θ) m
  have hE : ‖endWeight η β Θ G n‖ ≤ R.cutCost*g :=
    (endWeight_bound (T:=Θ) le_rfl).trans (mul_le_mul hcc hg (norm_nonneg _) hcC)
  let V : Margin m → ℂ := meanMark η β W e M
  let D : Margin m → ℤ := fun x => (j:ℤ)-i+Margin.site x-Margin.size x
  let a : Margin m → ℂ := fun x => if x ∈ Margin.fit m (i-o) (j-e-i) then
    (Margin.mass (law η β Θ) x : ℂ) * (cutWeight Θ m G (i-Margin.site x) *
      (V x * reply Θ W S e δ (j-i+Margin.site x-Margin.size x))) else 0
  let b : Margin m → ℂ := fun x => (((law η β Θ).survival m*Margin.mass (law η β Θ) x : ℝ) : ℂ) *
    V x * replyAt Θ W S e δ₀ (D x)
  have hmain : (pairMain Θ (W n) i j e o m (measuredAt (W n) S j e) G
        (sided s (padL d 0 n i 2 M) false) +
      pairMain Θ (W n) i j e o m (measuredAt (W n) S j e) G
        (sided s (padL d 0 n i 2 M) true))/2 = ∑' x, a x := by
    have hf : ∑' x, a x = ∑ x ∈ Margin.fit m (i-o) (j-e-i), a x :=
      tsum_eq_sum fun x hx => ite_eq_right hx
    rw [H.pairMain_eq hm (he.trans hδ) hij hn hoi,H.pairMain_eq hm (he.trans hδ) hij hn hoi,
      ← sum_add_distrib,sum_div,hf]
    refine sum_congr rfl fun x hx => ?_
    refine Eq.trans ?_ (ite_eq_left hx).symm
    simp only [Complex.real_smul]
    change _ = _*(_*((marked η β W e M false x + marked η β W e M true x)/2*_))
    ring
  have hrb (x : Margin m) := H.replyAt_bound (Θ:=Θ) hs hJ he (D x)
  -- each group
  have ht (x : Margin m) : ‖a x - endWeight η β Θ G n * b x‖ ≤
      3*R.cutCost*g*(R.cutCost*ρ)*(R.cutRate^K+R.cutRate^(δ₀-e)) *
        (Margin.mass (law η β Θ) x * ‖V x‖ * (Margin.size x:ℝ)^0) +
      4*R.cutCost*g*(R.cutCost*ρ)/(K:ℝ)^8 *
        (Margin.mass (law η β Θ) x * ‖V x‖ * (Margin.size x:ℝ)^8) := by
    have hM := Margin.positive (law η β Θ) x
    have hsz : Margin.site x ≤ Margin.size x := by have := Margin.right x; omega
    have hy₀ : 0 ≤ R.cutRate^K := pow_nonneg hr₀ _
    have hy₁ : 0 ≤ R.cutRate^(δ₀-e) := pow_nonneg hr₀ _
    have hrb' : ‖replyAt Θ W S e δ₀ (D x)‖ ≤ R.cutCost*ρ := by
      refine (hrb x).trans ?_
      rw [← hρ]
      exact mul_le_mul_of_nonneg_right hcc hρ₀
    by_cases hx : x ∈ Margin.fit m (i-o) (j-e-i)
    · have hx' := Margin.mem_fit.mp hx
      have hDx : (D x).toNat = j-i+Margin.site x-Margin.size x := by
        change ((j:ℤ)-i+Margin.site x-Margin.size x).toNat = _
        omega
      have hDe : (e:ℤ) ≤ D x := by
        change (e:ℤ) ≤ (j:ℤ)-i+Margin.site x-Margin.size x
        omega
      have hrD : replyAt Θ W S e δ₀ (D x) =
          reply Θ W S e δ₀ (j-i+Margin.site x-Margin.size x) := by
        rw [replyAt,ite_eq_left hDe,hDx]
      have h₁ := cutWeight_limit (T:=Θ) (n:=n) (y:=i-Margin.site x) R hG (by omega) (by omega)
      have h₂ := H.reply_change (Θ:=Θ) hs hJ R (D:=j-i+Margin.site x-Margin.size x) (δ:=δ)
        (δ':=δ₀) (by omega) he hδ
      have h₃ := H.reply_bound (Θ:=Θ) hs hJ (D:=j-i+Margin.site x-Margin.size x) (δ:=δ)
        (by omega) (by omega)
      have h₄ : ‖reply Θ W S e δ (j-i+Margin.site x-Margin.size x)‖ ≤ R.cutCost*ρ := by
        refine h₃.trans ?_
        rw [← hρ]
        exact mul_le_mul_of_nonneg_right hcc hρ₀
      have h₅ : R.cutRate^(i-Margin.site x-o-m) ≤
          R.cutRate^K+((Margin.size x:ℝ)/K)^8 := by
        rw [show i-Margin.site x-o-m = (i-o-m)-Margin.site x by omega]
        exact split_decay hr₀ hr₁ hK (by omega) hsz
      have h₆ : ‖cutWeight Θ m G (i-Margin.site x) -
          ((law η β Θ).survival m:ℂ)*endWeight η β Θ G n‖ ≤
          3*(R.cutCost*g)*(R.cutRate^K+((Margin.size x:ℝ)/K)^8) :=
        h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hg hcC) (by norm_num)) h₅ (pow_nonneg hr₀ _) (by positivity))
      have ha : a x - endWeight η β Θ G n * b x = (Margin.mass (law η β Θ) x:ℂ)*V x*
          ((cutWeight Θ m G (i-Margin.site x) -
              ((law η β Θ).survival m:ℂ)*endWeight η β Θ G n)*
            reply Θ W S e δ (j-i+Margin.site x-Margin.size x) +
          ((law η β Θ).survival m:ℂ)*endWeight η β Θ G n*
            (reply Θ W S e δ (j-i+Margin.site x-Margin.size x) -
              reply Θ W S e δ₀ (j-i+Margin.site x-Margin.size x))) := by
        have ha' : a x = (Margin.mass (law η β Θ) x : ℂ) * (cutWeight Θ m G (i-Margin.site x) *
            (V x * reply Θ W S e δ (j-i+Margin.site x-Margin.size x))) := ite_eq_left hx
        have hb' : b x = (((law η β Θ).survival m*Margin.mass (law η β Θ) x : ℝ) : ℂ) *
            V x * reply Θ W S e δ₀ (j-i+Margin.site x-Margin.size x) := by
          rw [← hrD]
        rw [ha',hb']
        push_cast
        ring
      have h₇ : ‖((law η β Θ).survival m:ℂ)*endWeight η β Θ G n‖ ≤ R.cutCost*g := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hv]
        exact (mul_le_of_le_one_left (norm_nonneg _) hv₁).trans hE
      rw [ha,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hM]
      have h₈ : ‖(cutWeight Θ m G (i-Margin.site x) -
              ((law η β Θ).survival m:ℂ)*endWeight η β Θ G n)*
            reply Θ W S e δ (j-i+Margin.site x-Margin.size x) +
          ((law η β Θ).survival m:ℂ)*endWeight η β Θ G n*
            (reply Θ W S e δ (j-i+Margin.site x-Margin.size x) -
              reply Θ W S e δ₀ (j-i+Margin.site x-Margin.size x))‖ ≤
          3*(R.cutCost*g)*(R.cutRate^K+((Margin.size x:ℝ)/K)^8)*(R.cutCost*ρ) +
          R.cutCost*g*(2*(R.cutCost*ρ)*R.cutRate^(δ₀-e)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        rw [← hρ] at h₂
        exact add_le_add (mul_le_mul h₆ h₄ (norm_nonneg _) (by positivity))
          (mul_le_mul h₇ h₂ (norm_nonneg _) (by positivity))
      refine (mul_le_mul_of_nonneg_left h₈ (by positivity)).trans ?_
      have hpos : 0 ≤ Margin.mass (law η β Θ) x*‖V x‖*
          (R.cutCost*g*(R.cutCost*ρ)*(R.cutRate^(δ₀-e)+(Margin.size x:ℝ)^8/(K:ℝ)^8)) := by
        positivity
      rw [div_pow]
      refine le_trans (le_add_of_nonneg_right hpos) (le_of_eq ?_)
      ring
    · have ha' : a x = 0 := ite_eq_right hx
      rw [ha',zero_sub,norm_neg,norm_mul]
      by_cases hDe : (e:ℤ) ≤ D x
      · have hs' : i-o < Margin.site x := by
          by_contra hh
          refine hx (Margin.mem_fit.mpr ⟨by omega,?_⟩)
          change (e:ℤ) ≤ (j:ℤ)-i+Margin.site x-Margin.size x at hDe
          omega
        have h₁ : (1:ℝ) ≤ (Margin.size x:ℝ)^8/(K:ℝ)^8 := by
          rw [← div_pow]
          refine one_le_pow₀ ?_
          rw [le_div_iff₀ hK₀,one_mul]
          exact_mod_cast (by omega : K ≤ Margin.size x)
        have h₂ : ‖b x‖ ≤ Margin.mass (law η β Θ) x*‖V x‖*(R.cutCost*ρ) := by
          rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hv hM)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left hM hv₁) (norm_nonneg _)) hrb' (norm_nonneg _) (by positivity)
        have h₃ : 0 ≤ 3*R.cutCost*g*(R.cutCost*ρ)*(R.cutRate^K+R.cutRate^(δ₀-e)) *
            (Margin.mass (law η β Θ) x * ‖V x‖ * (Margin.size x:ℝ)^0) := by positivity
        refine le_trans ?_ (le_add_of_nonneg_left h₃)
        calc
          _ ≤ R.cutCost*g*(Margin.mass (law η β Θ) x*‖V x‖*(R.cutCost*ρ)) :=
            mul_le_mul hE h₂ (norm_nonneg _) (by positivity)
          _ ≤ R.cutCost*g*(Margin.mass (law η β Θ) x*‖V x‖*(R.cutCost*ρ))*
              (4*((Margin.size x:ℝ)^8/(K:ℝ)^8)) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
          _ = _ := by ring
      · have hb' : b x = 0 := by
          change _*_*replyAt Θ W S e δ₀ (D x) = 0
          rw [replyAt,ite_eq_right hDe,mul_zero]
        rw [hb',norm_zero,mul_zero]
        positivity
  obtain ⟨h₀,h₀'⟩ := Margin.controlled R hC 0
  obtain ⟨h₈,h₈'⟩ := Margin.controlled R hC 8
  have hsum := (h₀.mul_left (3*R.cutCost*g*(R.cutCost*ρ)*(R.cutRate^K+R.cutRate^(δ₀-e)))).add
    (h₈.mul_left (4*R.cutCost*g*(R.cutCost*ρ)/(K:ℝ)^8))
  have hd : Summable fun x => ‖a x - endWeight η β Θ G n * b x‖ :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) ht
  have hb : Summable b := by
    refine Summable.of_norm_bounded (h₀.mul_right
      (((law η β Θ).c+(law η β Θ).K)*(6*(1+probeCost J ‖S 2‖ e)))) fun x => ?_
    have hM := Margin.positive (law η β Θ) x
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hv hM),pow_zero,mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hM hv₁) (norm_nonneg _))
      (hrb x) (norm_nonneg _) (by positivity)
  have ha : Summable a :=
    (hd.of_norm.add (hb.mul_left (endWeight η β Θ G n))).congr fun x => sub_add_cancel _ _
  rw [hmain,bulkSum]
  change ‖∑' x, a x - endWeight η β Θ G n * ∑' x, b x‖ ≤ _
  rw [← tsum_mul_left,← ha.tsum_sub (hb.mul_left _)]
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum ht hsum).trans ?_)
  rw [Summable.tsum_add (h₀.mul_left _) (h₈.mul_left _),tsum_mul_left,tsum_mul_left]
  have hy₀ : 0 ≤ R.cutRate^K := pow_nonneg hr₀ _
  have hy₁ : 0 ≤ R.cutRate^(δ₀-e) := pow_nonneg hr₀ _
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀' (by positivity))
    (mul_le_mul_of_nonneg_left h₈' (by positivity))).trans ?_
  have hb₀ := Margin.bound_nonneg R 0
  have hb₈ := Margin.bound_nonneg R 8
  rw [← hρ,Cluster.Rates.bulkCost]
  obtain ⟨Y,hY⟩ : ∃ Y, Y = R.cutRate^K+R.cutRate^(δ₀-e) := ⟨_,rfl⟩
  have hY₀ : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY]
  have h₁ : 0 ≤ R.cutCost*g*(R.cutCost*ρ)*Y*(Margin.bound R 0*C) := by positivity
  have h₂ : 0 ≤ 4*R.cutCost*g*(R.cutCost*ρ)*Y*(Margin.bound R 8*C) := by positivity
  have h₃ : 0 ≤ 4*R.cutCost*g*(R.cutCost*ρ)*(1/(K:ℝ)^8)*(Margin.bound R 0*C) := by positivity
  refine le_trans (le_add_of_nonneg_right (add_nonneg (add_nonneg h₁ h₂) h₃)) (le_of_eq ?_)
  ring

end Sweeps

end SpinMoment

end Kpz.ThermalTransport.FiniteRow
