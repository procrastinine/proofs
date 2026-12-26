import Kpz.ThermalCorrected.CurrentBlock
import Kpz.ThermalRegister.CutImagEnd

/-!
# The averaged current under long rows

The current between two sites is averaged over imaginary time with the energy of an interval. A long row changes this energy
by an amount proportional to the rate of the rotor and rotates the current. It therefore also rotates the averaged current. The constant grows exponentially with
the length of the interval, so the interval has to be short compared with the logarithm of the size of the registers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Pencil Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

section Perturb
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
theorem imaginary_neg (H : Mat ι) (t : ℝ) (X : Mat ι) : imaginary H (-t) X = imaginary (-H) t X := by
  simp only [imaginary,ThermalState.weight,neg_neg,neg_smul,smul_neg]

/-- A small change of the energy, with an exponential constant. -/
theorem imaginary_near {H H' : Mat ι} {M : ℝ} (hH : ‖H‖ ≤ M) (hH' : ‖H'‖ ≤ M) (t : ℝ) (X : Mat ι) :
    ‖imaginary H' t X-imaginary H t X‖ ≤ 2*|t| *Real.exp (2*|t| *M)*(‖H'-H‖*‖X‖) := by
  have hpos {H H' : Mat ι} (hH : ‖H‖ ≤ M) (hH' : ‖H'‖ ≤ M) {s : ℝ} (hs : 0 ≤ s) :
      ‖imaginary H' s X-imaginary H s X‖ ≤ 2*s*Real.exp (2*s*M)*(‖H'-H‖*‖X‖) := by
    have h₁ := norm_imaginary_difference H H' X s hs (fun _ => 0) (fun _ => Commute.zero_right _)
      (g:=fun _ => Real.exp (2*s*M)*(2*‖H'-H‖*‖X‖)) (intervalIntegrable_const) fun t ht => ?_
    · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₁
      refine h₁.trans_eq (by ring)
    · rw [sub_zero]
      have h₂ := norm_imaginary H' X t
      rw [abs_of_nonneg ht.1] at h₂
      have h₃ : Real.exp (2*(s-t)*‖H‖) ≤ Real.exp (2*(s-t)*M) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH (by linarith [ht.2]))
      have h₄ : Real.exp (2*t*‖H'‖) ≤ Real.exp (2*t*M) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH' (by linarith [ht.1]))
      calc _ ≤ Real.exp (2*(s-t)*M)*(2*‖H'-H‖*(Real.exp (2*t*M)*‖X‖)) := by gcongr; exact h₂.trans (by gcongr)
        _ = Real.exp (2*(s-t)*M)*Real.exp (2*t*M)*(2*‖H'-H‖*‖X‖) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hpos hH hH' ht
  · have h₁ := hpos (H:=-H) (H':=-H') (by rwa [norm_neg]) (by rwa [norm_neg]) (neg_nonneg.mpr ht)
    rw [← imaginary_neg,← imaginary_neg,neg_neg,show -H'- -H = -(H'-H) by abel,norm_neg] at h₁
    rwa [abs_of_nonpos ht]

omit [Nonempty ι] in
theorem imaginary_sub (H : Mat ι) (t : ℝ) (X Y : Mat ι) : imaginary H t (X-Y) = imaginary H t X-imaginary H t Y := by
  simp only [imaginary,Matrix.mul_sub,Matrix.sub_mul]

omit [Nonempty ι] in
theorem average_bound {H X : Mat ι} {β D : ℝ} (h : ∀ t : ℝ, |t| ≤ |β| → ‖imaginary H t X‖ ≤ D) : ‖imagAverage H β X‖ ≤ D := by
  rw [imagAverage_apply]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=D) fun a ha => h _ ?_).trans_eq (by rw [sub_zero,abs_one,mul_one])
  rw [Set.uIoc_of_le zero_le_one] at ha
  rw [abs_neg,abs_mul,abs_of_pos ha.1]
  exact mul_le_of_le_one_left (abs_nonneg β) ha.2

/-- The average over imaginary time under small changes of the energy and of the operator. -/
theorem average_near {H H' : Mat ι} {M : ℝ} (hH : ‖H‖ ≤ M) (hH' : ‖H'‖ ≤ M) (β : ℝ) (X X' : Mat ι) :
    ‖imagAverage H' β X'-imagAverage H β X‖ ≤ Real.exp (2*|β| *M)*(‖X'-X‖+2*|β| *(‖H'-H‖*‖X‖)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hH
  have h₁ : ‖imagAverage H' β (X'-X)‖ ≤ Real.exp (2*|β| *M)*‖X'-X‖ := average_bound fun t ht => (norm_imaginary H' (X'-X) t).trans (by gcongr)
  have h₂ : ‖imagAverage H' β X-imagAverage H β X‖ ≤ 2*|β| *Real.exp (2*|β| *M)*(‖H'-H‖*‖X‖) := by
    refine imagAverage_difference H' H β X fun t ht => (imaginary_near hH hH' t X).trans ?_
    gcongr
  have h₃ : imagAverage H' β X'-imagAverage H β X = imagAverage H' β (X'-X)+(imagAverage H' β X-imagAverage H β X) := by
    rw [map_sub]
    abel
  rw [h₃]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit [Nonempty ι] in
/-- A factor that commutes with the energy can be taken out of the average. -/
theorem average_factor {H A : Mat ι} (h : Commute H A) (β : ℝ) (X : Mat ι) :
    imagAverage H β (A*X) = A*imagAverage H β X ∧ imagAverage H β (X*A) = imagAverage H β X*A := by
  have hw (t : ℝ) : Commute (ThermalState.weight H t) A := commute_weight H t h
  have h₁ (t : ℝ) : imaginary H t (A*X) = A*imaginary H t X ∧ imaginary H t (X*A) = imaginary H t X*A := by
    simp only [imaginary]
    constructor
    · calc _ = ThermalState.weight H (-t)*A*X*ThermalState.weight H t := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [(hw (-t)).eq]; simp only [Matrix.mul_assoc]
    · calc _ = ThermalState.weight H (-t)*X*(A*ThermalState.weight H t) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [← (hw t).eq]; simp only [Matrix.mul_assoc]
  constructor
  · have h₂ := imagAverage_map H β X (LinearMap.mulLeft ℂ A)
    simp only [LinearMap.mulLeft_apply] at h₂
    rw [h₂,imagAverage_apply]
    exact intervalIntegral.integral_congr fun t _ => (h₁ _).1
  · have h₂ := imagAverage_map H β X (LinearMap.mulRight ℂ A)
    simp only [LinearMap.mulRight_apply] at h₂
    rw [h₂,imagAverage_apply]
    exact intervalIntegral.integral_congr fun t _ => (h₁ _).2

end Perturb
variable {d n : ℕ} [NeZero d] (η ξ : Bond d) (S : Cartesian (One d)) (β : ℝ)

/-- The currents of the components of the spin, averaged over imaginary time with the energy of some bonds. -/
def meanFlow (I : Finset (Fin n)) (c : ℕ) : Cartesian (Obs d (n+1)) := fun a => imagAverage (bondEnergy η I) β (flow ξ S (n+1) c a)

theorem meanFlow_site (α : Type) [Fintype α] [DecidableEq α] (I : Finset (Fin n)) (c : ℕ) (i k : Fin 2) :
    siteHom α (Cfg d (n+1)) (Rotor.pauli (meanFlow η ξ S β I c) i k) =
      imagAverage (siteHom α (Cfg d (n+1)) (bondEnergy η I)) β (siteHom α (Cfg d (n+1)) (Rotor.pauli (flow ξ S (n+1) c) i k)) := by
  rw [← imagAverage_hom,pauli_map (imagAverage (bondEnergy η I) β)]
  rfl

theorem bond_pad (b : Fin n) : η.bondF 0 (n+1) (b.val : ℤ) = padL d 0 (n+1) b.val 2 η.h := by
  rw [Bond.bondF,dite_eq_left (by have := b.isLt; constructor <;> omega)]
  congr 1

/-- A bound for the four combinations of the currents between two sites. -/
def flowSize : ℝ := ∑ i, ∑ k, ‖Rotor.pauli (fun a => η.jcur2 (S a)) i k‖

theorem flow_size {c : ℕ} (hc : c+2 ≤ n) (i k : Fin 2) : ‖Rotor.pauli (flow η S n c) i k‖ ≤ flowSize η S := by
  have h₁ : Rotor.pauli (flow η S n c) i k = padL d 0 n c 2 (Rotor.pauli (fun a => η.jcur2 (S a)) i k) := (pauli_map (padL d 0 n c 2) _ i k).symm
  rw [h₁]
  refine (Experiment.norm_padL_le hc 0 _).trans ?_
  exact (single_le_sum (f:=fun k => ‖Rotor.pauli (fun a => η.jcur2 (S a)) i k‖) (fun _ _ => norm_nonneg _) (mem_univ k)).trans
    (single_le_sum (f:=fun i => ∑ k, ‖Rotor.pauli (fun a => η.jcur2 (S a)) i k‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i))

theorem flowSize_nonneg : 0 ≤ flowSize η S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

section Window
variable {m : ℕ} {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ)
  {η ξ S} (hη : Isotropic η S) (hξ : Isotropic ξ S) (hS : Spins S S₁ S₂)
include hη hξ hS

/-- A long row rotates the averaged currents with the entries of the rotor. -/
theorem mean_turn (hC : 0 ≤ C) (hK : 0 ≤ K) {w : ℕ} (hw : 2*w+1 ≤ m) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d (n+1))}, RowField W₁ W₂ W K h C G T w →
      ∀ {a b c : ℕ}, m ≤ a → a ≤ c → c+(m+1) ≤ b → b ≤ n+1 → ∀ I : Finset (Fin n), (∀ x ∈ I, a ≤ x.val ∧ x.val+(m+1) ≤ b) → ∀ i l,
        ‖turnBy (passage T a b) (siteHom α _ (Rotor.pauli (meanFlow η ξ S β I c) i l))-
            ∑ i', ∑ k, auxHom α (Cfg d (n+1)) (G.wheel i l i' k)*siteHom α _ (Rotor.pauli (meanFlow η ξ S β I c) i' k)‖ ≤
              Real.exp (2*|β| *(I.card*‖η.h‖))*(I.card+1)*(b-a : ℕ)*(A*δ) ∧
          ‖turnBy (passage T a b)ᴴ (siteHom α _ (Rotor.pauli (meanFlow η ξ S β I c) i l))-
            ∑ i', ∑ k, siteHom α _ (Rotor.pauli (meanFlow η ξ S β I c) i' k)*auxHom α (Cfg d (n+1)) (G.wheel' i l i' k)‖ ≤
              Real.exp (2*|β| *(I.card*‖η.h‖))*(I.card+1)*(b-a : ℕ)*(A*δ) := by
  obtain ⟨A,hA,H⟩ := flow_turn W₁ W₂ W K h C hη hξ hS hC hK hw
  let B := flowSize ξ S
  have hB : 0 ≤ B := flowSize_nonneg ξ S
  refine ⟨A*(1+8*|β| *B),by positivity,fun {n α} _ _ _ {δ G T} R {a b c} ha hac hb hbn I hI i l => ?_⟩
  have hδ := R.pos
  let q := passage T a b
  let H₀ : Joint α d (n+1) := siteHom α _ (bondEnergy η I)
  let F (i k : Fin 2) : Joint α d (n+1) := siteHom α _ (Rotor.pauli (flow ξ S (n+1) c) i k)
  have hq : q*qᴴ = 1 ∧ qᴴ*q = 1 := passage_unit _ _
  have hq' : qᴴ*qᴴᴴ = 1 ∧ qᴴᴴ*qᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hq.2,hq.1⟩
  have hF (i k) : ‖F i k‖ ≤ B := (norm_siteHom α _).trans (flow_size ξ S (by omega) i k)
  let N : ℝ := (b-a : ℕ)*(A*δ)
  have hN : 0 ≤ N := by positivity
  have hE {U : Joint α d (n+1)} (hU : ∀ x ∈ I, ‖turnBy U (siteHom α _ (padL d 0 (n+1) x.val 2 η.h))-siteHom α _ (padL d 0 (n+1) x.val 2 η.h)‖ ≤ N) :
      ‖turnBy U H₀-H₀‖ ≤ I.card*N := by
    simp only [H₀,bondEnergy,bond_pad,map_sum,turnBy_sum]
    rw [← sum_sub_distrib]
    exact (norm_sum_le_of_le _ hU).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hM : ‖H₀‖ ≤ I.card*‖η.h‖ := (norm_siteHom α _).trans (bondEnergy_norm η I)
  have hg (Y : Mat α) (hY : ‖Y‖ ≤ 1) : ‖auxHom α (Cfg d (n+1)) Y‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar α (Cfg d (n+1))) _).trans hY
  have hc (Y : Mat α) : Commute H₀ (auxHom α (Cfg d (n+1)) Y) := (aux_site_comm _ _).symm
  have hmain {U X : Joint α d (n+1)} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (h₁ : ‖turnBy U H₀-H₀‖ ≤ I.card*N) (h₂ : ‖turnBy U (F i l)-X‖ ≤ N) (h₃ : ‖X‖ ≤ 4*B) :
      ‖turnBy U (imagAverage H₀ β (F i l))-imagAverage H₀ β X‖ ≤ Real.exp (2*|β| *(I.card*‖η.h‖))*(I.card+1)*(b-a : ℕ)*(A*(1+8*|β| *B)*δ) := by
    rw [turn_average hU.2]
    refine (average_near hM (by rw [turnBy_norm_eq hU.2]; exact hM) β X (turnBy U (F i l))).trans ?_
    have h₄ : 2*|β| *(‖turnBy U H₀-H₀‖*‖X‖) ≤ 2*|β| *(I.card*N*(4*B)) := by gcongr
    have h₅ : N+2*|β| *(I.card*N*(4*B)) ≤ (I.card+1)*(N*(1+8*|β| *B)) := by
      have k₁ : 0 ≤ (I.card:ℝ)*N := by positivity
      have k₂ : 0 ≤ N*(8*|β| *B) := by positivity
      nlinarith
    calc _ ≤ Real.exp (2*|β| *(I.card*‖η.h‖))*((I.card+1)*(N*(1+8*|β| *B))) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [N]; ring
  have hsum (Y : Fin 2 → Fin 2 → Joint α d (n+1)) (hY : ∀ i k, ‖Y i k‖ ≤ B) : ‖∑ i, ∑ k, Y i k‖ ≤ 4*B := by
    refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun k _ => hY i k).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hbond (x : Fin n) (hx : x ∈ I) := (H R ha (hI x hx).1 (hI x hx).2 hbn).2
  have hfl := (H R ha hac hb hbn).1 i l
  constructor
  · have h₁ := hmain (U:=q) hq (hE fun x hx => (hbond x hx).1) hfl.1 (hsum _ fun i' k => (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hg _ (G.wheel_norm i l i' k))).trans (hF i' k)))
    rw [meanFlow_site]
    refine le_trans (le_of_eq (congrArg norm (congrArg _ ?_))) h₁
    rw [map_sum]
    refine sum_congr rfl fun i' _ => ?_
    rw [map_sum]
    exact sum_congr rfl fun k _ => by rw [(average_factor (hc _) β _).1,meanFlow_site]
  · have h₁ := hmain (U:=qᴴ) hq' (hE fun x hx => (hbond x hx).2) hfl.2 (hsum _ fun i' k => (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hg _ (G.wheel'_norm i l i' k))).trans (hF i' k)))
    rw [meanFlow_site]
    refine le_trans (le_of_eq (congrArg norm (congrArg _ ?_))) h₁
    rw [map_sum]
    refine sum_congr rfl fun i' _ => ?_
    rw [map_sum]
    exact sum_congr rfl fun k _ => by rw [(average_factor (hc _) β _).2,meanFlow_site]

end Window
end Kpz.ThermalCorrected
