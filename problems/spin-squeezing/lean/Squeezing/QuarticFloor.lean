module

public import Squeezing.ChordAngles
public import Squeezing.AllTime

@[expose] public section

/-!
# All-time lower bound for every even quartic spin energy

The odd cubic p obtained by differencing an even quartic satisfies
p(5m)+10p(m)=5p(3m). A charge-proportional chord would instead require
the corresponding inverse-sine difference to be strictly positive.
The residual is of fifth order.
-/

noncomputable section
namespace Squeezing.ChargeWave
open ChainOperators Conjecture

private theorem angle_bounds {a z ε : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1/10)
    (hd : |distance a/2-z| ≤ ε) (hs : ε ≤ 1/10) :
    z-2*ε ≤ |angle a| ∧ |angle a| ≤ 11/10*z+2*ε ∧
    |(|angle a|-Real.arcsin z)| ≤ 2*ε := by
  have hu : distance a/2 ∈ Set.Icc (0:ℝ) (1/2) := by
    have h0 : 0 ≤ distance a := norm_nonneg _
    exact ⟨by linarith,by linarith [(abs_le.mp hd).2]⟩
  have hh := FifthOrder.close hu ⟨hz,by linarith⟩ hd
  have ht := FifthOrder.shallow ⟨hz,h1⟩
  rw [abs_angle]
  exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2],hh⟩

private theorem signs {a b c : ℝ} (h : c+10*a = 5*b)
    (ha : 10*|a| < 5*|b|) (hc : |c| < 5*|b|) :
    |c|+10*|a| = 5*|b| ∧ |b-3*a| = |(|b|-3*|a|)| := by
  rcases le_total 0 a with ha'|ha' <;>
    rcases le_total 0 b with hb'|hb' <;>
    rcases le_total 0 c with hc'|hc' <;>
    simp [abs_of_nonneg,abs_of_nonpos,ha',hb',hc'] at ha hc ⊢ <;>
      first | linarith | constructor
  all_goals first | linarith | rw [←abs_neg (b-3*a)]; congr 1; ring

theorem fifth_obstruction {a b c x ε : ℝ} (he : c+10*a = 5*b)
    (hx : 0 < x) (hs : x ≤ 1/256) (hε : ε ≤ x/100)
    (h₁ : |distance a/2-x| ≤ ε)
    (h₃ : |distance b/2-3*x| ≤ ε)
    (h₅ : |distance c/2-5*x| ≤ ε) :
    x^5 ≤ ε ∧ |(|angle b-3*angle a|-4*x^3)| ≤ 33*ε := by
  have hsm : ε ≤ 1/10 := by linarith
  obtain ⟨_,ha,ha'⟩ := angle_bounds hx.le (by linarith) h₁ hsm
  obtain ⟨hb,hb',hb''⟩ := angle_bounds (by positivity) (by linarith) h₃ hsm
  obtain ⟨_,hc,hc'⟩ := angle_bounds (by positivity) (by linarith) h₅ hsm
  have hh : |angle c+10*angle a-5*angle b| ≤ 1 := by
    apply (abs_sub _ _).trans
    apply le_trans (add_le_add_left (abs_add_le (angle c) (10*angle a)) _)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10),
      abs_of_pos (by norm_num : (0:ℝ)<5)]
    linarith only [ha,hb',hc,hε,hs]
  have hid := signs (lift_relation he hh)
    (by linarith only [ha,hb,hε,hx]) (by linarith only [hb,hc,hε,hx])
  have hf := FifthOrder.fifth hx.le (by linarith)
  have hf' : x^5 ≤ ε := by
    linarith only [hf,hid.1,(abs_le.mp ha').1,(abs_le.mp hb'').2,(abs_le.mp hc').1]
  have hb1 := FifthOrder.bounds (x:=x) ⟨hx.le,by linarith⟩
  have hb3 := FifthOrder.bounds (x:=3*x) ⟨by positivity,by linarith⟩
  have he' : |(|angle b|-3*|angle a|)-4*x^3| ≤ 33*ε := by
    rcases abs_le.mp ha' with ⟨h0,h1⟩
    rcases abs_le.mp hb'' with ⟨h2,h3⟩
    rw [abs_le]
    constructor <;> linarith only [hb1.1,hb1.2,hb3.1,hb3.2,h0,h1,h2,h3,hf',pow_nonneg hx.le 5]
  refine ⟨hf',?_⟩
  rw [hid.2]
  simpa only [abs_of_nonneg (show 0 ≤ 4*x^3 by positivity)] using
    (abs_abs_sub_abs_le_abs_sub (|angle b|-3*|angle a|) (4*x^3)).trans he'

variable {N : ℕ} {K : Op N}

/-- A successful quartic phase has a small chord and a tightly prescribed
cubic correction, independent of the number of complete turns. -/
theorem Fit.quartic_angles {a c t m L δ : ℝ} (hN : 0 < N)
    (hd : δ ≤ 1/10^12)
    (h : Fit N (wave (fun r => a*r^2+c*r^4) t) δ m L) :
    let p (z : ℝ) := t*((a*(z+1)^2+c*(z+1)^4)-(a*(z-1)^2+c*(z-1)^4))
    let x := m/(2*L)
    x^4 ≤ 10^10*δ ∧ |(|angle (p (3*m))-3*angle (p m)|-4*x^3)| ≤ 33*(10^10*δ*x) := by
  obtain ⟨hm,hL,_,_⟩ := h.control hN hd
  let p (z : ℝ) := t*((a*(z+1)^2+c*(z+1)^4)-(a*(z-1)^2+c*(z-1)^4))
  let x := m/(2*L)
  have hx : 0 < x := by unfold x; positivity
  have hs : x ≤ 1/256 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*L)).mpr
    linarith only [h.high,h.big]
  let ε := 10^10*δ*x
  have fit (k : ℝ) (hh :
      |L*chord (wave (fun r => a*r^2+c*r^4) t) (k*m)-k*m| ≤ 10^10*δ*m) :
      |distance (p (k*m))/2 - k*x| ≤ ε := by
    rw [difference] at hh
    rw [show distance (p (k*m))/2 - k*x =
        (L*distance (p (k*m))-k*m)/(2*L) by unfold x; field_simp,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<2*L)]
    apply (div_le_div_of_nonneg_right hh (by positivity : 0≤2*L)).trans
    exact le_of_eq (by unfold ε x; ring)
  have h1 := fit 1 (by simpa only [one_mul] using h.center)
  rw [one_mul,one_mul] at h1
  have hid : p (5*m)+10*p m=5*p (3*m) := by unfold p; ring
  have hf := fifth_obstruction hid hx hs
    (show ε ≤ x/100 by unfold ε; linarith only [mul_le_mul_of_nonneg_right hd hx.le])
    h1 (fit 3 h.triple) (fit 5 h.quintuple)
  refine ⟨?_,hf.2⟩
  change x^4 ≤ 10^10*δ
  apply (mul_le_mul_iff_of_pos_right hx).mp
  rw [←pow_succ]
  exact hf.1

/-- The test only uses the initial law of Q and the even quartic phase.
In particular the coefficients can be negative or depend on size. -/
theorem quartic_fit {a c t m L δ : ℝ} (hN : 0 < N)
    (hd : δ ≤ 1/10^12)
    (h : Fit N (wave (fun r => a*r^2+c*r^4) t) δ m L) :
    (1:ℝ)/10^24 ≤ δ^5*(N:ℝ)^2 := by
  obtain ⟨_,hL,_,_⟩ := h.control hN hd
  let x := m/(2*L)
  have hu : x^4 ≤ 10^10*δ := (h.quartic_angles hN hd).1
  have hh := pow_le_pow_left₀ hL.le h.small 4
  have he : m^4 = 16*L^4*x^4 := by unfold x; field_simp; ring
  have hlow := pow_le_pow_left₀ (by positivity) h.low 4
  rw [div_pow,show (Real.sqrt N)^4 = (N:ℝ)^2 by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]] at hlow
  have hl := mul_le_mul hh hu (by positivity) (by positivity)
  have hn : 0 < (N:ℝ)^2 := by positivity
  apply (mul_le_mul_iff_of_pos_right hn).mp
  linarith only [hlow,he,hl,hn]

/-- The optimized Wineland cost squared is bounded from below by a
constant times N^(-4/5), uniformly over all times and coefficients. -/
theorem mixed_floor (hK : Rotational K) (hN : 10^10 ≤ N)
    (a c t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger
      (K+Axial.profile N (fun r => a*r^2+c*r^4)) t (plusX N)) q) :
    (1/10^24) / (N:ℝ)^(4/5:ℝ) < q := by
  by_contra! hq
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N:ℝ) := by linarith
  let G := (N:ℝ)^(2/5:ℝ)
  have hG : 1 ≤ G := Real.one_le_rpow hn (by norm_num)
  have hG' : 0 < G := by linarith
  have hg2 : G^2 = (N:ℝ)^(4/5:ℝ) := by
    unfold G
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hg5 : G^5 = (N:ℝ)^2 := by
    unfold G
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  let δ := 1/10^12/G
  have hd : δ ≤ 1/10^12 := by
    apply (div_le_iff₀ hG').2
    linarith
  have hd' : 0 < δ := by unfold δ; positivity
  have heq : (1/10^24)/(N:ℝ)^(4/5:ℝ) = δ^2 := by
    rw [←hg2]
    unfold δ
    rw [div_pow]
    norm_num
  rw [heq] at hq
  have hw := h.weaken hq
  rw [hK.witness _ (Rotational.commute_profile hK.z _),evolution] at hw
  obtain ⟨m,L,hf⟩ := fit_of_squeezing (u:=wave (fun m => a*m^2+c*m^4) t) hN
    (fun _ => norm_phase _) (fun m => by simp [wave,show (-m)^4=m^4 by ring]) hd' hd hw
  have hh := quartic_fit (by omega) hd hf
  have ht : δ^5*(N:ℝ)^2 = 1/10^60 := by
    unfold δ
    rw [div_pow,hg5,div_mul_cancel₀ _ (by positivity : (N:ℝ)^2 ≠ 0)]
    norm_num
  rw [ht] at hh
  norm_num at hh

end Squeezing.ChargeWave
