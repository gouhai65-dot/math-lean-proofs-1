module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Int.Basic

/-!
# An integer test for exceptional approximations

The index, numerator and positive denominator vary independently. The vanishing of
the last integer below is equivalent to a square condition when the index is nonzero.
-/

@[expose] public section

namespace ExactResults.DriftTest

def j (p q : ℤ) := 2*q^2 - (p-q)^2

def r (n p q : ℤ) := q*(p+q) - j p q*n

def w (p q : ℤ) := p^2 + q^2

def m (p q : ℤ) := j p q - 4*p*q

def k (n p q : ℤ) := w p q - 2*j p q*n

def disc (n p q : ℤ) := 2*(k n p q)^2 - (j p q)^2

def a (n p q : ℤ) := m p q - 4*k n p q*n

def b (n p q : ℤ) := k n p q*(j p q-a n p q) - disc n p q*n

variable {n p q : ℤ}

theorem k_eq (n p q : ℤ) : k n p q = 2*r n p q - j p q := by
  unfold k r w j
  ring

theorem circle (p q : ℤ) : m p q ^ 2 + j p q ^ 2 = 2 * w p q ^ 2 := by
  unfold m w j
  ring

theorem identity (n p q : ℤ) :
    a n p q ^ 2 - disc n p q = 8 * n * b n p q := by
  unfold b a disc k
  linear_combination circle p q

theorem zero_iff (hn : 0 < n) : b n p q = 0 ↔ a n p q ^ 2 = disc n p q := by
  rw [← sub_eq_zero (a := a n p q ^ 2), identity]
  simp [hn.ne']

theorem zero_product (hn : 0 < n) (hb : b n p q = 0) :
    n * a n p q ^ 2 = k n p q * (j p q-a n p q) := by
  rw [(zero_iff hn).mp hb, mul_comm n]
  exact (sub_eq_zero.mp hb).symm


theorem j_pos (hn : 0 < n) (hq : 0 < q) (hb : b n p q = 0) : 0 < j p q := by
  by_contra! h
  have hw : 0 < w p q := by unfold w; nlinarith [sq_nonneg p]
  have hl : w p q ≤ k n p q := by
    unfold k
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hn.le]
  have hk := lt_of_lt_of_le hw hl
  have hm : m p q < 2 * w p q := by
    by_contra! hh
    nlinarith [circle p q, sq_nonneg (j p q), sq_nonneg (m p q - 2 * w p q),
      mul_le_mul_of_nonneg_right hh hw.le]
  have ha : -(2 * k n p q) < a n p q := by
    by_contra! hh
    have he := (zero_iff hn).mp hb
    unfold disc at he
    nlinarith [sq_nonneg (j p q), sq_nonneg (a n p q + 2 * k n p q),
      mul_le_mul_of_nonneg_right hh hk.le]
  unfold a at ha
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ n by omega) hk.le]

theorem both_nonzero (hn : 0 < n) (hq : 0 < q) (hb : b n p q = 0) :
    k n p q ≠ 0 ∧ a n p q ≠ 0 := by
  have e := (zero_iff hn).mp hb
  unfold disc at e
  have hj := j_pos hn hq hb
  have hk : k n p q ≠ 0 := by
    intro hk
    rw [hk] at e
    nlinarith [sq_nonneg (a n p q)]
  refine ⟨hk,fun ha => ?_⟩
  have hf := zero_product hn hb
  rw [ha] at hf
  simp [hk,hj.ne'] at hf


lemma no_common_odd_prime (hpq : IsCoprime p q) {t : ℤ} (ht : Prime t)
    (hj : t ∣ j p q) (hw : t ∣ w p q) : t ∣ (2 : ℤ) := by
  by_contra h
  have hq : ¬ t ∣ q := by
    intro hq
    have hp : t ∣ p^2 := by
      convert dvd_sub hw (dvd_pow hq (by decide : 2 ≠ 0)) using 1
      unfold w
      ring
    exact ht.not_isUnit (hpq.isUnit_of_dvd' (ht.dvd_of_dvd_pow hp) hq)
  have e : j p q + w p q = 2*(q*(p+q)) := by unfold j w; ring
  have hh : t ∣ 2*(q*(p+q)) := e ▸ dvd_add hj hw
  have hs := (ht.dvd_mul.mp ((ht.dvd_mul.mp hh).resolve_left h)).resolve_left hq
  have hd : t ∣ 2*q^2 := by
    convert dvd_sub hw (dvd_mul_of_dvd_left hs (p-q)) using 1
    unfold w
    ring
  exact hq (ht.dvd_of_dvd_pow ((ht.dvd_mul.mp hd).resolve_left h))

lemma prime_of_zero (hn : 0 < n) (hpq : IsCoprime p q) (hb : b n p q = 0)
    {t : ℤ} (ht : Prime t) (ha : t ∣ a n p q) : t ∣ (2 : ℤ) := by
  by_cases h : t ∣ (2 : ℤ)
  · exact h
  have ha2 := dvd_pow ha (by decide : 2 ≠ 0)
  have e := (zero_iff hn).mp hb
  unfold disc at e
  have hi : t ∣ k n p q * (j p q - a n p q) := by
    rw [← zero_product hn hb]
    exact dvd_mul_of_dvd_right ha2 n
  have hpair : t ∣ j p q ∧ t ∣ k n p q := by
    rcases ht.dvd_mul.mp hi with hk | hj
    · have hs : t ∣ j p q ^ 2 := by
        rw [show j p q ^ 2 = 2 * k n p q ^ 2 - a n p q ^ 2 by linarith]
        exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hk (by decide : 2 ≠ 0)) _) ha2
      exact ⟨ht.dvd_of_dvd_pow hs,hk⟩
    · have hj' : t ∣ j p q := by simpa using dvd_add hj ha
      have hs : t ∣ 2 * k n p q ^ 2 := by
        rw [show 2 * k n p q ^ 2 = a n p q ^ 2 + j p q ^ 2 by linarith]
        exact dvd_add ha2 (dvd_pow hj' (by decide : 2 ≠ 0))
      exact ⟨hj',ht.dvd_of_dvd_pow ((ht.dvd_mul.mp hs).resolve_left h)⟩
  apply no_common_odd_prime hpq ht hpair.1
  have hw := dvd_add hpair.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpair.1 2) n)
  simpa only [k, sub_add_cancel] using hw


lemma four_not_dvd (hpq : IsCoprime p q) : ¬ (4 : ℤ) ∣ j p q := by
  intro hj
  have h₀ : (2 : ℤ) ∣ j p q := dvd_trans (by decide : (2 : ℤ) ∣ 4) hj
  have h : (2 : ℤ) ∣ (p-q)^2 := by
    convert dvd_sub (dvd_mul_right 2 (q^2)) h₀ using 1
    unfold j
    ring
  have hs := Int.prime_two.dvd_of_dvd_pow h
  have he : (4 : ℤ) ∣ 2*q^2 := by
    rw [show 2*q^2 = j p q + (p-q)^2 by unfold j; ring]
    exact dvd_add hj (pow_dvd_pow_of_dvd hs 2)
  have hq : (2 : ℤ) ∣ q := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    omega
  exact Int.prime_two.not_isUnit (hpq.isUnit_of_dvd' (by simpa using dvd_add hs hq) hq)

lemma small_if_two_primary {x : ℤ} (h : ∀ t : ℤ, Prime t → t ∣ x → t ∣ 2)
    (h4 : ¬ (4 : ℤ) ∣ x) : x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 := by
  have hu : ∀ y : ℤ, y ∣ x → ¬ (2 : ℤ) ∣ y → IsUnit y := by
    intro y hy h2
    by_contra hn
    obtain ⟨t,ht,hd⟩ := Int.exists_prime_and_dvd
      (mt Int.isUnit_iff_natAbs_eq.mpr hn)
    have he := ht.associated_of_dvd Int.prime_two (h t ht (hd.trans hy))
    exact h2 (he.dvd'.trans hd)
  by_cases h2 : (2 : ℤ) ∣ x
  · obtain ⟨y,rfl⟩ := h2
    have hodd : ¬ (2 : ℤ) ∣ y := by omega
    rcases Int.isUnit_iff.mp (hu y (dvd_mul_left y 2) hodd) with rfl|rfl <;> norm_num
  rcases Int.isUnit_iff.mp (hu x (dvd_refl _) h2) with rfl|rfl <;> simp

theorem a_values (hn : 0 < n) (hpq : IsCoprime p q) (hb : b n p q = 0) :
    a n p q = 1 ∨ a n p q = -1 ∨ a n p q = 2 ∨ a n p q = -2 := by
  apply small_if_two_primary (fun _ ht ha => prime_of_zero hn hpq hb ht ha)
  intro h
  apply four_not_dvd hpq
  rw [show j p q = a n p q + 4 * (p*q+k n p q*n) by unfold a m; ring]
  exact dvd_add h (dvd_mul_right ..)

theorem a_mod_four (n p q : ℤ) : a n p q % 4 = j p q % 4 := by
  rw [show a n p q = j p q - 4 * (p*q+k n p q*n) by unfold a m; ring]
  omega

theorem gap_square (p q : ℤ) :
    4*q^2 = m p q + 2*w p q + j p q := by
  unfold m j w
  ring


/-- A normalized Pell solution, with a sign and a scale. -/
def Shape (J Q δ ν : ℤ) : Prop :=
  0 < J ∧ 0 < Q ∧ J^2+1=2*Q^2 ∧ (δ=1 ∨ δ= -1) ∧ (ν=1 ∨ ν=2)

lemma normalized {c f t : ℤ} (hc : c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2)
    (hf : c%4=f%4) (ht : 2 ∣ t+f) :
    ∃ J Q δ ν : ℤ, (δ=1 ∨ δ= -1) ∧ (ν=1 ∨ ν=2) ∧
      c=ν*δ ∧ f=ν*J ∧ t=ν*Q := by
  rcases hc with rfl|rfl|rfl|rfl
  · exact ⟨f,t,1,1,by simp⟩
  · exact ⟨f,t,-1,1,by simp⟩
  · exact ⟨f/2,t/2,1,2,by omega⟩
  · exact ⟨f/2,t/2,-1,2,by omega⟩

theorem scale_sign (hn : 0 < n) (hq : 0 < q) (hpq : IsCoprime p q) (hb : b n p q = 0) :
    ∃ J Q δ ν : ℤ, Shape J Q δ ν ∧ n=Q*(J-δ) ∧
      j p q=ν*J ∧ k n p q=ν*Q ∧ a n p q=ν*δ := by
  obtain ⟨J,Q,δ,ν,hd,hv,he,hj,hk⟩ := normalized (a_values hn hpq hb) (a_mod_four n p q)
    (show 2 ∣ k n p q + j p q by rw [k_eq]; omega)
  have hδ : δ^2=1 := by rcases hd with rfl | rfl <;> norm_num
  have hJ : 0 < J := by
    have := j_pos hn hq hb
    rcases hv with rfl|rfl <;> omega
  have hν : ν^2 ≠ 0 := pow_ne_zero _ (show ν ≠ 0 by omega)
  have hh := (zero_iff hn).mp hb
  unfold disc at hh
  rw [he,hj,hk] at hh
  have hp : J^2+1 = 2*Q^2 := by
    apply mul_left_cancel₀ hν
    linear_combination hh - ν^2*hδ
  have hprod : n = Q*(J-δ) := by
    have heq := zero_product hn hb
    rw [he,hj,hk] at heq
    apply mul_left_cancel₀ hν
    linear_combination heq - n*ν^2*hδ
  have hQ : 0 < Q := by
    by_contra! h
    have h0 := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ J-δ by omega)
    omega
  exact ⟨J,Q,δ,ν,⟨hJ,hQ,hp,hd,hv⟩,hprod,hj,hk,he⟩

end ExactResults.DriftTest
