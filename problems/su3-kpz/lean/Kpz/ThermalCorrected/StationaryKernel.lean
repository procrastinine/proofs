import Kpz.ThermalCorrected.StationaryResponse
import Kpz.ThermalCorrected.CellStrings

/-!
# A stationary response as an average over pairs of sites

The finite average with a triangular weight equals an average over all
pairs of sites in a window. The value for one pair is a sum over marks,
where each mark is followed by a response at the remaining distance.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal

open Kpz.Setting

variable {X I J : Type} {p : X → ℂ} {a : X → ℤ} {g : ℕ → ℂ} {q : J → ℂ} {len : J → ℕ}
  {items : ℕ → Finset J} {e N : ℕ} {A B C D : ℝ}

/-- A finite average as a sum over pairs of sites. -/
theorem finite_pairs {p : I → ℂ} {l : I → ℤ} (h : Summable fun i => ‖p i‖) (k : ℝ) (N : ℕ) :
    finite p l k N = (∑ x ∈ range N, ∑ y ∈ range N,
      ph k ((y:ℤ)-x) * ∑' i, if (y:ℤ)-x = l i then p i else 0)/N := by
  classical
  have hc (i : I) : (cN N (l i):ℂ)*(ph k (l i)*p i) = ∑ z ∈ range N ×ˢ range N,
      if (z.2:ℤ)-z.1 = l i then ph k ((z.2:ℤ)-z.1)*p i else 0 := by
    rw [← sum_filter,sum_congr rfl (g:=fun _ => ph k (l i)*p i) (fun z hz => by
      rw [(mem_filter.mp hz).2]),sum_const,nsmul_eq_mul,cN]
  have hs (z : ℕ × ℕ) : Summable fun i => if (z.2:ℤ)-z.1 = l i then ph k ((z.2:ℤ)-z.1)*p i else 0 :=
    Summable.of_norm_bounded h fun i => by
      split
      · rw [norm_mul,norm_ph,one_mul]
      · rw [norm_zero]
        exact norm_nonneg _
  rw [finite]
  simp only [hc]
  rw [tsum_div_const,Summable.tsum_finsetSum fun z _ => hs z,sum_product]
  refine congrArg (· / (N:ℂ)) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by rw [mul_ite,mul_zero]

/-- The response at a given distance from a mark. -/
def tail (g : ℕ → ℂ) (q : J → ℂ) (len : J → ℕ) (items : ℕ → Finset J) (e : ℕ) (E : ℤ) : ℂ :=
  if (e:ℤ) ≤ E then ∑ l ∈ Lengths.strings len items (E.toNat-e),
    weight q l * g (E.toNat-e-duration len l) else 0

lemma tail_sum (h : Lengths len items) (E : ℤ) :
    HasSum (fun z : ℕ × List J => if E = (e:ℤ)+z.1+(duration len z.2:ℕ) then
      g z.1 * weight q z.2 else 0) (tail g q len items e E) := by
  classical
  by_cases he : (e:ℤ) ≤ E
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, E = (e:ℤ)+n := ⟨(E-e).toNat,by omega⟩
    have hn : ((e:ℤ)+n).toNat-e = n := by omega
    rw [tail,ite_eq_left he,hn]
    let f : List J ↪ ℕ × List J := ⟨fun l => (n-duration len l,l),
      fun _ _ h => congrArg Prod.snd h⟩
    have hs : ∑ l ∈ Lengths.strings len items n, weight q l * g (n-duration len l) =
        ∑ z ∈ (Lengths.strings len items n).map f, if (e:ℤ)+n = (e:ℤ)+z.1+(duration len z.2:ℕ) then
          g z.1 * weight q z.2 else 0 := by
      rw [sum_map]
      refine sum_congr rfl fun l hl => ?_
      have hl' := h.mem_strings.mp hl
      change _ = if (e:ℤ)+n = (e:ℤ)+(n-duration len l:ℕ)+(duration len l:ℕ) then
        g (n-duration len l) * weight q l else 0
      rw [ite_eq_left (by omega),mul_comm]
    rw [hs]
    refine hasSum_sum_of_ne_finset_zero fun z hz => ite_eq_right fun hh => hz ?_
    refine mem_map.mpr ⟨z.2,h.mem_strings.mpr (by omega),Prod.ext ?_ rfl⟩
    change n-duration len z.2 = z.1
    omega
  · rw [tail,ite_eq_right he]
    have hz : (fun z : ℕ × List J => if E = (e:ℤ)+z.1+(duration len z.2:ℕ) then
        g z.1 * weight q z.2 else 0) = fun _ => 0 := funext fun z => ite_eq_right (by omega)
    rw [hz]
    exact hasSum_zero

/-- The contribution of one pair of sites. -/
def kernel (p : X → ℂ) (a : X → ℤ) (g : ℕ → ℂ) (q : J → ℂ) (len : J → ℕ)
    (items : ℕ → Finset J) (e : ℕ) (E : ℤ) : ℂ := ∑' x, p x * tail g q len items e (E-a x)

/-- Delays of a mark that is followed by a source at distance at least e. -/
def lag (e k : ℕ) : ℤ := (e:ℤ)+k

theorem kernel_sum (h : Lengths len items)
    (hs : Summable fun z => ‖amplitudes (amplitudes p g) (weight q) z‖) (E : ℤ) :
    (∑' z, if E = delays (delays a (lag e)) (fun w => (duration len w:ℤ)) z then
      amplitudes (amplitudes p g) (weight q) z else 0) = kernel p a g q len items e E := by
  let F : X × (ℕ × List J) → ℂ := fun z =>
    if E = delays (delays a (lag e)) (fun w => (duration len w:ℤ)) ((z.1,z.2.1),z.2.2) then
      amplitudes (amplitudes p g) (weight q) ((z.1,z.2.1),z.2.2) else 0
  have hF : Summable F := by
    refine Summable.of_norm_bounded ((Equiv.prodAssoc X ℕ (List J)).symm.summable_iff.mpr hs)
      fun z => ?_
    change ‖ite _ _ _‖ ≤ ‖amplitudes (amplitudes p g) (weight q) ((z.1,z.2.1),z.2.2)‖
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have he : (∑' z, if E = delays (delays a (lag e)) (fun w => (duration len w:ℤ)) z then
      amplitudes (amplitudes p g) (weight q) z else 0) = ∑' z, F z :=
    ((Equiv.prodAssoc X ℕ (List J)).symm.tsum_eq _).symm
  rw [he,hF.tsum_prod,kernel]
  refine tsum_congr fun x => ?_
  have hx := ((tail_sum (g:=g) (q:=q) (e:=e) h (E-a x)).mul_left (p x)).tsum_eq
  rw [← hx]
  refine tsum_congr fun z => ?_
  change (if E = a x+((e:ℤ)+z.1)+(duration len z.2:ℕ) then p x*g z.1*weight q z.2 else 0) = _
  rw [mul_ite,mul_zero,mul_assoc]
  exact if_congr (by omega) rfl rfl

/-- The stationary response is an average over pairs. -/
theorem stationary_pairs (h : Lengths len items)
    (hs : Summable fun z => ‖amplitudes (amplitudes p g) (weight q) z‖) (k : ℝ) (N : ℕ) :
    stationary (amplitudes p g) (delays a (lag e)) q len k N =
      (∑ x ∈ range N, ∑ y ∈ range N,
        ph k ((y:ℤ)-x) * kernel p a g q len items e ((y:ℤ)-x))/N := by
  rw [stationary,finite_pairs hs]
  refine congrArg (· / (N:ℂ)) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rw [kernel_sum h hs]

/-- A pair average is close to the stationary response if each row is. -/
theorem stationary_close (h : Lengths len items)
    (hs : Summable fun z => ‖amplitudes (amplitudes p g) (weight q) z‖) (k : ℝ) (hN : 0 < N)
    {G : ℕ → ℕ → ℂ}
    (hG : ∀ x < N, ∑ y ∈ range N, ‖G x y - kernel p a g q len items e ((y:ℤ)-x)‖ ≤ C) :
    ‖(∑ x ∈ range N, ∑ y ∈ range N, ph k ((y:ℤ)-x) * G x y)/N -
      stationary (amplitudes p g) (delays a (lag e)) q len k N‖ ≤ C := by
  have hN₀ : (0:ℝ) < N := by exact_mod_cast hN
  rw [stationary_pairs h hs,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ hN₀]
  refine (norm_sum_le_of_le _ (n:=fun _ => C) fun x hx => ?_).trans_eq ?_
  · rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun y _ => ?_) (hG x (mem_range.mp hx)))
    rw [← mul_sub,norm_mul,norm_ph,one_mul]
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

end Kpz.ThermalTransport.FiniteRow.Renewal
