import Kpz.ThermalOrder.Step
import Kpz.ThermalOrder.NoBallistic

/-!
# A power saving for the current in a block

The one-step theorem is linear in the charge, so it follows for every charge once the ranges of the coefficient matrices span all charges. Induction over the length then gives approximate primitives of the
current in all blocks. The error is smaller than the size of the current in a block of `s` sites, which is of order `√s`, by a power of `s` divided by a power of the logarithm of the length of the chain.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι σ : Type} [Fintype ι] {D : ι → One d}

/-- The current of the charge with coefficients `v` improves by one step of the induction. -/
def Gains (η : Bond d) (β : ℝ) (ψ : One d) (D : ι → One d) (v : ι → ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ θ Λ K₀ : ℝ, 0 < θ → 1 ≤ Λ → 1 ≤ K₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ᶠ u : ℝ in atTop, ∀ (s n : ℕ) (B : ℝ), (s:ℝ) = u^160 → (n:ℝ)+3 ≤ Real.exp (u^5) →
    1 ≤ B → B ≤ s → Solved (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (fun i => placeAt (η.jcur2 (D i)) n) Λ (loss K₀ B δ) growth s → ∀ x : ℤ, s ≤ x → x+2*s ≤ n →
      Prim (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (Out x s) ((C₁+θ*Λ)*s*√s) (θ*loss K₀ B δ s*√s) (θ*growth s) (∑ a, (v a:ℂ)•lump (placeAt (η.jcur2 (D a)) n) x s)

theorem Gains.zero (hψ : Admissible η ψ) : Gains η β ψ D 0 := by
  refine ⟨0,le_rfl,fun θ Λ K₀ hθ hΛ hK => ⟨1,one_pos,fun δ hδ _ => Eventually.of_forall fun u s n B _ _ hB _ _ x _ _ => ?_⟩⟩
  have h₁ := loss_nonneg (δ:=δ) (show 0 ≤ K₀ by linarith) (show 0 ≤ B by linarith) s
  have h₂ := growth_nonneg s
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,sum_const_zero]
  exact (Prim.zero (hψ.exponent β n)).mono (by positivity) (by positivity) (by positivity)

theorem Gains.add (hψ : Admissible η ψ) {v w : ι → ℝ} (hv : Gains η β ψ D v) (hw : Gains η β ψ D w) : Gains η β ψ D (v+w) := by
  obtain ⟨C₁,hC₁,h₁⟩ := hv
  obtain ⟨C₂,hC₂,h₂⟩ := hw
  refine ⟨C₁+C₂,by positivity,fun θ Λ K₀ hθ hΛ hK => ?_⟩
  obtain ⟨δ₁,hδ₁,k₁⟩ := h₁ (θ/2) Λ K₀ (by positivity) hΛ hK
  obtain ⟨δ₂,hδ₂,k₂⟩ := h₂ (θ/2) Λ K₀ (by positivity) hΛ hK
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun δ hδ hδ' => ?_⟩
  filter_upwards [k₁ δ hδ (hδ'.trans (min_le_left _ _)),k₂ δ hδ (hδ'.trans (min_le_right _ _))] with u r₁ r₂ s n B hs hn hB hBs hS x hx hx'
  simp only [Pi.add_apply,Complex.ofReal_add,add_smul,sum_add_distrib]
  exact ((r₁ s n B hs hn hB hBs hS x hx hx').add (hψ.exponent β n) (r₂ s n B hs hn hB hBs hS x hx hx')).mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

/-- One conserved ordered sum gives the improvement for the charges in the range of its coefficients. -/
theorem Conserved.gains {w w' m : ℕ} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'} (hZ : Conserved η D c Z U m) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) (y : ι → ℝ) : Gains η β ψ D ((pairMatrix c).mulVecLin y) := by
  let G := h.field.limit β
  obtain ⟨b,hb⟩ := h.solve hD G y
  obtain ⟨C₁,hC₁,h₁⟩ := hZ.step h G
  let S := 1+∑ e, |b e|
  have hS₀ : ∑ e, ‖(b e:ℂ)‖ ≤ S := by
    simp only [S,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have hS₁ : 1 ≤ S := by
    have : 0 ≤ ∑ e, |b e| := sum_nonneg fun _ _ => abs_nonneg _
    simp only [S]
    linarith
  refine ⟨S*C₁,by positivity,fun θ Λ K₀ hθ hΛ hK => ?_⟩
  obtain ⟨δ₀,hδ₀,h₂⟩ := h₁ (θ/S) Λ K₀ (by positivity) hΛ hK
  refine ⟨δ₀,hδ₀,fun δ hδ hδ' => ?_⟩
  filter_upwards [h₂ δ hδ hδ'] with u r s n B hs hn hB hBs hS x hx hx'
  have hl := loss_nonneg (δ:=δ) (show 0 ≤ K₀ by linarith) (show 0 ≤ B by linarith) s
  have hg := growth_nonneg s
  have e₁ := combine (fun a => lump (placeAt (η.jcur2 (D a)) n) x s) c (fun a e => covariance₀ G (D a) (D e)) y b hb
  have e₂ : ∑ a, (((pairMatrix c).mulVecLin y a:ℝ):ℂ)•lump (placeAt (η.jcur2 (D a)) n) x s = ∑ a, ((∑ e, c (a,e)*y e:ℝ):ℂ)•lump (placeAt (η.jcur2 (D a)) n) x s := rfl
  rw [e₂,e₁]
  refine (Prim.sum (h.field.exponent β n) univ (fun e => (b e:ℂ)) _ (fun e _ => r s n B hs hn hB hBs hS e x hx hx') hS₀ (by positivity) (by positivity) (by positivity)).mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
  all_goals field_simp

theorem Ordered.gains {c : σ → ι × ι → ℝ} (ho : Ordered η D c) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) (v : ι → ℝ) : Gains η β ψ D v := by
  have hv : v ∈ ⨆ s, LinearMap.range (pairMatrix (c s)).mulVecLin := ho.2 ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive:=fun v => Gains η β ψ D v) _ hv ?_ (Gains.zero h.field) fun _ _ hv hw => Gains.add h.field hv hw
  rintro s _ ⟨y,rfl⟩
  obtain ⟨w,m,Z,L,R,he⟩ := ho.1 s
  exact (he.local_form h.conserved).gains h hD y

/-- The length at which the saving starts. -/
def onset (H₁ : ℝ) (n : ℕ) : ℝ := H₁*(1+Real.log (n+3))^32

theorem onset_ge {H₁ : ℝ} (h : 1 ≤ H₁) (n : ℕ) : 1 ≤ onset H₁ n := by
  have : 0 ≤ Real.log ((n:ℝ)+3) := Real.log_nonneg (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _
                                                       linarith)
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by linarith))

/-- A power saving in blocks for the currents of all the charges, with the exponent `δ`. -/
def Saved (η : Bond d) (β : ℝ) (ψ : One d) (D : ι → One d) (δ : ℝ) : Prop :=
  ∃ Λ K₀ H₁ : ℝ, 1 ≤ Λ ∧ 1 ≤ K₀ ∧ 1 ≤ H₁ ∧ ∀ n s : ℕ, Solved (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (fun i => placeAt (η.jcur2 (D i)) n) Λ (loss K₀ (onset H₁ n) δ) growth s

/-- **A power saving in blocks.** The current of each charge in a block of `s` sites is a time derivative up to an error of order `√s` times a small power of `onset/s`. -/
theorem Ordered.saved {c : σ → ι × ι → ℝ} (ho : Ordered η D c) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/160 ∧ Saved η β ψ D δ := by
  classical
  have hg (a : ι) := ho.gains h hD (Pi.single a 1)
  choose C₁ hC₁ hg using hg
  let Λ := 1+2*∑ a, C₁ a
  have hsum : 0 ≤ ∑ a, C₁ a := sum_nonneg fun a _ => hC₁ a
  have hΛ : 1 ≤ Λ := by simp only [Λ]; linarith
  obtain ⟨C,κ,hC,hκ,hrates⟩ := rates_exist η β h.field
  let b := 1+∑ i, ‖η.jcur2 (D i)‖
  have hb₀ : 0 ≤ ∑ i, ‖η.jcur2 (D i)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hb : 1 ≤ b := by simp only [b]; linarith
  have hbi (i : ι) : ‖η.jcur2 (D i)‖ ≤ b := by
    have := single_le_sum (f:=fun i => ‖η.jcur2 (D i)‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    simp only [b]
    linarith
  let K₀ := 1+16*C*b
  have hK₀ : 1 ≤ K₀ := by simp only [K₀]; nlinarith
  have hg' (a : ι) := hg a (1/2) Λ K₀ (by norm_num) hΛ hK₀
  choose δ₀ hδ₀ hg' using hg'
  obtain ⟨δ,hδ,hδ',hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/160 ∧ ∀ a, δ ≤ δ₀ a := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1/160,by norm_num,le_rfl,fun a => hι.elim a⟩
    · refine ⟨min (1/160) (univ.inf' univ_nonempty δ₀),lt_min (by norm_num) ((lt_inf'_iff _).mpr fun a _ => hδ₀ a),min_le_left _ _,fun a => (min_le_right _ _).trans (inf'_le _ (mem_univ a))⟩
  have hev := eventually_all.mpr fun a => hg' a δ hδ.le (hδa a)
  obtain ⟨u₀,hu₀⟩ := eventually_atTop.mp hev
  let H₁ := (max 1 u₀)^160
  have hH₁ : 1 ≤ H₁ := one_le_pow₀ (le_max_left _ _)
  refine ⟨δ,hδ,hδ',Λ,K₀,H₁,hΛ,hK₀,hH₁,fun n s => ?_⟩
  have hH := h.field.exponent β n
  have hB := onset_ge hH₁ n
  induction s with
  | zero => exact fun t ht => absurd ht (Nat.not_lt_zero t)
  | succ s ih =>
    intro t ht i x hx hx'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact ih t ht i x hx hx'
    have hl := loss_nonneg (δ:=δ) (show 0 ≤ K₀ by linarith) (show 0 ≤ onset H₁ n by linarith) t
    have hgr := growth_nonneg t
    rcases Nat.eq_zero_or_pos t with rfl | ht₀
    · have h₀ : lump (placeAt (η.jcur2 (D i)) n) x 0 = 0 := by simp [lump]
      rw [h₀]
      exact (Prim.zero hH).mono (by positivity) (by positivity) hgr
    have ht₁ : (0:ℝ) < t := by exact_mod_cast ht₀
    rcases le_total (onset H₁ n) t with hBt | hBt
    · let u := (t:ℝ)^(1/160:ℝ)
      have hu : (t:ℝ) = u^160 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul ht₁.le]
        norm_num
      have hu₁ : 0 ≤ u := Real.rpow_nonneg ht₁.le _
      have hlog : 0 ≤ Real.log ((n:ℝ)+3) := Real.log_nonneg (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _
                                                                linarith)
      have h₁ : u₀ ≤ u := by
        refine (le_max_right 1 u₀).trans (le_of_pow_le_pow_left₀ (n:=160) (by norm_num) hu₁ ?_)
        rw [← hu]
        exact (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans hBt
      have h₂ : (n:ℝ)+3 ≤ Real.exp (u^5) := by
        have : Real.log ((n:ℝ)+3) ≤ u^5 := by
          refine le_of_pow_le_pow_left₀ (n:=32) (by norm_num) (by positivity) ?_
          rw [← pow_mul,← hu]
          calc _ ≤ (1+Real.log ((n:ℝ)+3))^32 := pow_le_pow_left₀ hlog (by linarith) _
            _ ≤ onset H₁ n := le_mul_of_one_le_left (by positivity) hH₁
            _ ≤ _ := hBt
        calc _ = Real.exp (Real.log ((n:ℝ)+3)) := (Real.exp_log (by positivity)).symm
          _ ≤ _ := Real.exp_le_exp.mpr this
      have h₃ := hu₀ u h₁ i t n (onset H₁ n) hu h₂ hB hBt ih x hx hx'
      have h₄ : ∑ a, ((Pi.single i 1 : ι → ℝ) a:ℂ)•lump (placeAt (η.jcur2 (D a)) n) x t = lump (placeAt (η.jcur2 (D i)) n) x t := by
        rw [sum_eq_single i (fun a _ ha => by rw [Pi.single_eq_of_ne ha,Complex.ofReal_zero,zero_smul]) (fun h => absurd (mem_univ i) h),Pi.single_eq_same,Complex.ofReal_one,one_smul]
      rw [h₄] at h₃
      have h₅ : C₁ i+1/2*Λ ≤ Λ := by
        have := single_le_sum (f:=C₁) (fun a _ => hC₁ a) (mem_univ i)
        simp only [Λ]
        linarith
      have h₆ : 0 ≤ loss K₀ (onset H₁ n) δ t*√t := by positivity
      exact h₃.mono (by gcongr) (by linarith) (by linarith)
    · have h₁ : 1 ≤ (onset H₁ n/t)^δ := Real.one_le_rpow ((one_le_div ht₁).mpr hBt) hδ.le
      have h₂ : K₀ ≤ loss K₀ (onset H₁ n) δ t := le_mul_of_one_le_right (by linarith) h₁
      have h₃ := (hrates n).locals (l:=3) (A:=fun y => placeAt (η.jcur2 (D i)) n (y-0)) (current_field h le_rfl n i (hbi i) 0 (by norm_num)).1 (show 0 < b by linarith) (fun y => (placeAt_norm _ _ _).trans (hbi i)) (Ico x (x+t)) (fun _ => 1)
      have h₄ : √(∑ _y ∈ Ico x (x+t), ‖(1:ℂ)‖^2) = √(t:ℝ) := by simp
      rw [h₄] at h₃
      simp only [one_smul,sub_zero] at h₃
      refine (Prim.small hH h₃).mono (by positivity) ?_ hgr
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h₂) (Real.sqrt_nonneg _)
      simp only [K₀]
      push_cast
      linarith

end Kpz.ThermalOrder
