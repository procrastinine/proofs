import Kpz.ThermalCells.RingPair
import Kpz.YangianBoundary.UniformVariance
import Kpz.ThermalHierarchy.MixedDecay
import Kpz.ThermalHierarchy.PacketOverlap

/-!
# Overlaps of packets with a conserved charge on a ring

Let `X` be a conserved charge with a local density. The overlap of `X` with
the product of two packets of local observables, with the same slowly varying
amplitude `φ`, is close to the squared norm of `φ` times the overlap per site
of `X` with the product of the two total observables. The error at short
distances uses the variance of `X`, and distant observables contribute an
exponentially small amount.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d n : ℕ} {β : ℝ}

/-- The sum of the translates of a two-site observable with the amplitudes `φ`. -/
def ringPacket [NeZero n] (hL : 4 ≤ n) (Y : Two d) (φ : Fin n → ℝ) : ChainOp d n :=
  ∑ x, ((φ x:ℝ):ℂ) • link hL Y x

lemma link_le [NeZero n] (hL : 4 ≤ n) (Y : Two d) (x : Fin n) : ‖link hL Y x‖ ≤ ‖Y‖ := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact link_norm hL Y x

/-- The mean of each term of a translation-invariant sum with mean zero. -/
lemma link_zero [NeZero n] (hL : 4 ≤ n) {h Y : Two d}
    (hY : gibbs (hamiltonian hL h) β (hamiltonian hL Y) = 0) (x : Fin n) :
    gibbs (hamiltonian hL h) β (link hL Y x) = 0 := by
  rw [sum_mean hL h Y x] at hY
  exact (mul_eq_zero.mp hY).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))

variable [NeZero d]

lemma place_le (hL : 4 ≤ n+1) (Y : Two d) (a : Fin n) : ‖place a Y‖ ≤ ‖Y‖ := by
  rw [← link_open hL]
  exact link_norm hL Y _

lemma open_decay {K : ℝ} (U : UniformRing d K) (hL : 4 ≤ n+1) {h : Two d} (hh : hᴴ = h)
    (hK : ‖h‖ ≤ K) (Y W : Two d) {q : ℕ} (a b : Fin n) (h₁ : q ≤ a.val) (h₂ : a.val+2*q+3 ≤ b.val)
    (h₃ : b.val+q+1 ≤ n) :
    ‖connected (hamiltonian hL h) 1 (place a Y) (place b W)‖ ≤ 4*U.C*U.ρ^q*‖Y‖*‖W‖ := by
  have hs := supported_place Y a
  have hs' := supported_place W b
  have hU := U.pos
  have hU' := U.rate
  have ha : After q (place a Y) := (pad_after (toCfg Y)).weaken h₁
  have ha' : Before (a.val+2) (place a Y) := pad_before (toCfg Y)
  have hb : After b.val (place b W) := pad_after (toCfg W)
  have hb' : Before (n+1-q) (place b W) := (pad_before (toCfg W)).weaken (by omega)
  refine (U.separated (r := q) hh hK hL ha ha' hb hb' (by omega) (by omega)).trans ?_
  have h₄ := place_le hL Y a
  have h₅ := place_le hL W b
  gcongr

/-- Two observables at a distance of at least `R` on the ring are almost independent. -/
lemma link_decay [NeZero n] {K : ℝ} (U : UniformRing d K) (hL : 4 ≤ n) {h : Two d} (hh : hᴴ = h)
    (hK : ‖h‖ ≤ K) (Y W : Two d) {R : ℕ} (hR : 4 ≤ R) (r : Fin n) (h₁ : R ≤ r.val)
    (h₂ : r.val + R ≤ n) :
    ‖connected (hamiltonian hL h) 1 (link hL Y 0) (link hL W r)‖ ≤
      4*U.C*U.ρ^(R/8)*‖Y‖*‖W‖ := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨q,hq⟩ : ∃ q, q = R/8 := ⟨_,rfl⟩
  rw [← hq]
  obtain ⟨a,ha⟩ : ∃ a : Fin l, a.val = q := ⟨⟨q,by omega⟩,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b : Fin l, b.val = q+r.val := ⟨⟨q+r.val,by omega⟩,rfl⟩
  have hab : r + a.castSucc = b.castSucc := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite]
    simp only [Fin.val_castSucc,ha,hb]
    split_ifs <;> omega
  have h₄ := ringPair_add hL h Y W 1 0 0 r a.castSucc
  rw [zero_add,hab] at h₄
  unfold ringPair at h₄
  rw [evo_zero_time,evo_zero_time,link_open hL Y a,link_open hL W b] at h₄
  rw [h₄]
  exact open_decay U hL hh hK Y W a b (by omega) (by omega) (by omega)

lemma eighth_root {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ R : ℕ, Real.sqrt (ρ^(R/8)) ≤ ρ⁻¹*σ^R := by
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = ρ^((16:ℕ):ℝ)⁻¹ := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; positivity
  have hσ₁ : σ < 1 := by rw [hσ]; exact Real.rpow_lt_one hρ.le hρ' (by positivity)
  have hp : σ^16 = ρ := by rw [hσ]; exact Real.rpow_inv_natCast_pow hρ.le (by norm_num)
  refine ⟨σ,hσ₀,hσ₁,fun R => ?_⟩
  have h₁ : Real.sqrt (ρ^(R/8)) = σ^(8*(R/8)) := by
    rw [← hp,← pow_mul,show 16*(R/8) = 8*(R/8)*2 by ring,pow_mul,Real.sqrt_sq (by positivity)]
  rw [h₁,← div_eq_inv_mul,le_div_iff₀ hρ,← hp,← pow_add]
  exact pow_le_pow_of_le_one hσ₀.le hσ₁.le (by omega)

omit [NeZero d] in
/-- The covariance with a Hermitian observable is bounded by its standard deviation. -/
lemma connected_sq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H A : Matrix ι ι ℂ}
    (hH : Hᴴ = H) (hA : Aᴴ = A) (β : ℝ) (B : Matrix ι ι ℂ) :
    ‖connected H β A B‖^2 ≤ (connected H β A A).re*‖B‖^2 := by
  have h₁ : (ThermalState.centered H β A)ᴴ = ThermalState.centered H β A := by
    have : starRingEnd ℂ (gibbs H β A) = gibbs H β A := by rw [Kpz.ThermalTransport.gibbs_star _ _ _ hH,hA]
    rw [ThermalState.centered,conjTranspose_sub,conjTranspose_smul,hA,conjTranspose_one,Complex.star_def,this]
  have h₂ := gibbs_cauchy H (ThermalState.centered H β A) B β hH
  have h₃ : gibbs H β (ThermalState.centered H β A*ThermalState.centered H β A) = connected H β A A := by
    rw [gibbs_centered_mul,connected,connected,ThermalState.centered,mul_sub,mul_smul_comm,mul_one,gibbs_sub,
      gibbs_sub,gibbs_smul,gibbs_smul,gibbs_one _ _ hH]
    ring
  rw [h₁,h₃,gibbs_centered_mul] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine (Complex.re_le_norm _).trans ((norm_gibbs_le _ _ _ hH).trans ?_)
    refine (norm_mul_le _ _).trans (le_of_eq ?_)
    rw [Matrix.l2_opNorm_conjTranspose,sq]
  · have h₄ := gibbs_nonneg H (ThermalState.centered H β A) β hH
    rwa [h₁,h₃] at h₄

/-- **The overlap of two packets with a conserved charge.** -/
theorem ring_overlap (d : ℕ) [NeZero d] {K : ℝ} (hK₁ : 1 ≤ K) (hβ : |β| ≤ K) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ σ < 1 ∧ ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n) {h k : Two d},
      hᴴ = h → kᴴ = k → ‖h‖ ≤ K → ‖k‖ ≤ K → Commute (hamiltonian hL h) (hamiltonian hL k) →
      ∀ {Y W : Two d}, ‖Y‖ ≤ K → ‖W‖ ≤ K →
      gibbs (hamiltonian hL h) β (hamiltonian hL Y) = 0 →
      gibbs (hamiltonian hL h) β (hamiltonian hL W) = 0 → ∀ (φ : Fin n → ℝ) {R : ℕ}, 4 ≤ R →
      ‖connected (hamiltonian hL h) β (hamiltonian hL k) (ringPacket hL Y φ*ringPacket hL W φ) -
        connected (hamiltonian hL h) β (hamiltonian hL k) (hamiltonian hL Y*hamiltonian hL W)/n*
          ((∑ x, φ x^2 : ℝ):ℂ)‖ ≤
        C*(Real.sqrt n*(R:ℝ)^3*Packet.gap φ 1 + (n:ℝ)^2*σ^R*∑ x, φ x^2) := by
  have hK : 0 ≤ K := by linarith
  obtain ⟨V,hV,hvar⟩ := uniform_tilt d hK
  obtain ⟨U⟩ := UniformRing.exists_uniform d (by positivity : 0 ≤ |β| *K+K)
  obtain ⟨σ,hσ,hσ',hroot⟩ := eighth_root U.rate U.decay
  have hU := U.pos
  have hUr := U.rate
  obtain ⟨F,hF⟩ : ∃ F, F = (2+26*(K*K))*(1+K)*(Real.sqrt (4*U.C*(1+K)^2)*U.ρ⁻¹) := ⟨_,rfl⟩
  have hF₀ : 0 ≤ F := by rw [hF]; positivity
  refine ⟨K*K*Real.sqrt V + 2*F + 1,σ,by positivity,hσ,hσ',?_⟩
  intro n _ hL h k hh hk hhK hkK hc Y W hYK hWK hY hW φ R hR
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hH := hamiltonian_star hL hh
  have hX := hamiltonian_star hL hk
  have hXn : ‖hamiltonian hL k‖ ≤ (1+K)*n := by
    refine (ring_norm hL k).trans ?_
    nlinarith
  let g (x y : Fin n) : ℂ :=
    connected (hamiltonian hL h) β (hamiltonian hL k) (link hL Y x*link hL W y)
  have hlink (x y : Fin n) : ‖link hL Y x*link hL W y‖ ≤ K*K :=
    (norm_mul_le _ _).trans (mul_le_mul ((link_le hL Y x).trans hYK) ((link_le hL W y).trans hWK)
      (norm_nonneg _) hK)
  have ht (x y z : Fin n) : g (x+z) (y+z) = g x y := by
    simp only [g,connected]
    rw [← gibbs_change (rotate d z) (hamiltonian hL h) (hamiltonian hL k*(link hL Y x*link hL W y)),
      ← gibbs_change (rotate d z) (hamiltonian hL h) (link hL Y x*link hL W y),product_change,
      product_change,rotate_hamiltonian,rotate_hamiltonian,rotate_link,rotate_link]
  have hnear (x y : Fin n) : ‖g x y‖ ≤ K*K*Real.sqrt V*Real.sqrt n := by
    have h₁ := connected_sq hH hX β (link hL Y x*link hL W y)
    have h₂ := hvar hL hh hk hhK hkK (Equiv.refl (Cfg d n)) (H := hamiltonian hL h)
      (X := hamiltonian hL k) rfl rfl (β := β) (s := 0) hβ (by norm_num)
    have h₃ : connected (tilt (hamiltonian hL h) β (hamiltonian hL k) 0) 1 (hamiltonian hL k)
        (hamiltonian hL k) = connected (hamiltonian hL h) β (hamiltonian hL k)
        (hamiltonian hL k) := by
      simp only [connected,tilt_gibbs]
    rw [h₃] at h₂
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (h₁.trans ?_)
    rw [mul_pow,mul_pow,Real.sq_sqrt hV,Real.sq_sqrt (by positivity)]
    calc _ ≤ V*n*(K*K)^2 := mul_le_mul ((le_abs_self _).trans h₂)
          (pow_le_pow_left₀ (norm_nonneg _) (hlink x y) 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hfar (r : Fin n) (h₁ : R ≤ r.val) (h₂ : r.val + R ≤ n) : ‖g 0 r‖ ≤ F*n*σ^R := by
    have h₃ := Mixed.overlap_decay (β := β) hH hX hc (link_zero hL hY 0) (link_zero hL hW r)
      (ε := 4*U.C*(1+K)^2*U.ρ^(R/8)) (D := (1+K)*n) (by positivity) (by nlinarith) hXn
      (fun s hs => by
        rw [tilt_hamiltonian]
        have h₄ : ‖tilt h β k s‖ ≤ |β| *K+K := by
          refine (tilt_norm h k (β := β) le_rfl
            (by rw [abs_of_nonneg hs.1]; exact hs.2)).trans ?_
          rw [abs_abs]
          gcongr
        refine (link_decay U hL (tilt_herm hh hk β s) h₄ Y W hR r h₁ h₂).trans ?_
        have h₅ : ‖Y‖*‖W‖ ≤ (1+K)^2 := by
          rw [sq]
          exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by linarith)
        calc _ = 4*U.C*U.ρ^(R/8)*(‖Y‖*‖W‖) := by ring
          _ ≤ 4*U.C*U.ρ^(R/8)*(1+K)^2 := mul_le_mul_of_nonneg_left h₅ (by positivity)
          _ = _ := by ring)
    refine h₃.trans ?_
    rw [Real.sqrt_mul (by positivity)]
    have h₄ : ‖link hL Y 0‖*‖link hL W r‖ ≤ K*K :=
      mul_le_mul ((link_le hL Y 0).trans hYK) ((link_le hL W r).trans hWK) (norm_nonneg _) hK
    have h₅ := hroot R
    calc _ ≤ (2+26*(K*K))*((1+K)*n)*(Real.sqrt (4*U.C*(1+K)^2)*(U.ρ⁻¹*σ^R)) := by gcongr
      _ = _ := by rw [hF]; ring
  have hsum (Y W : Two d) (φ : Fin n → ℝ) : connected (hamiltonian hL h) β (hamiltonian hL k)
      (ringPacket hL Y φ*ringPacket hL W φ) = ∑ x, ∑ y, ((φ x*φ y:ℝ):ℂ)*
        connected (hamiltonian hL h) β (hamiltonian hL k) (link hL Y x*link hL W y) := by
    unfold ringPacket
    rw [Finset.sum_mul_sum]
    simp only [connected_sum_right]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [smul_mul_smul_comm,← Complex.ofReal_mul,connected,connected,mul_smul_comm,gibbs_smul,
      gibbs_smul]
    ring
  have hone (Y : Two d) : ringPacket hL Y (fun _ => 1) = hamiltonian hL Y := by
    unfold ringPacket
    simp only [Complex.ofReal_one,one_smul]
    rfl
  have h₁ := Packet.packet_overlap g ht φ (R := R) (by positivity) (by positivity) hnear hfar
  have h₂ := hsum Y W (fun _ => 1)
  rw [hone,hone] at h₂
  simp only [mul_one,Complex.ofReal_one,one_mul] at h₂
  rw [hsum,h₂]
  refine h₁.trans ?_
  have hG := Packet.gap_nonneg φ 1
  have hS : 0 ≤ ∑ x, φ x^2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨a,ha⟩ : ∃ a, a = Real.sqrt n*(R:ℝ)^3*Packet.gap φ 1 := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = (n:ℝ)^2*σ^R*∑ x, φ x^2 := ⟨_,rfl⟩
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have hb₀ : 0 ≤ b := by rw [hb]; positivity
  rw [← ha,← hb]
  have h₃ : 0 ≤ K*K*Real.sqrt V := by positivity
  calc _ = K*K*Real.sqrt V*a + 2*F*b := by rw [ha,hb]; ring
    _ ≤ _ := by nlinarith [mul_nonneg h₃ hb₀,mul_nonneg hF₀ ha₀]

end Kpz.Yangian.Periodic
