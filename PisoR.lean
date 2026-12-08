/-
# Teorema do Piso Polinomial de r(n) e Detector de Gêmeos g(n) (30/11/2026)

Formalização em Lean 4 (zero `sorry`, axiomas padrão) dos resultados exatos de
`ataque_A_piso_G.py` sobre o coeficiente `r(n)` de `R(q)` e o detector
`g(n) = r(n) + r(n - 2)` de `G(q) = (1 + q²) R(q)`:

  1. `r_primo` : `r(p) = 0` para todo primo `p`.
  2. `r_quadrado_primo` : `r(p²) = 5·p·(p² - 1)²` para todo primo `p`.
  3. `r_semiprimo` : para primos distintos `p ≠ q`,
       `r(p·q) = 5·(p + q)·(p·q + 1 - p - q)·(p·q + 1 + p + q)`.
  4. `r_pos_composto` : `r(n) > 0` para todo inteiro composto `n ≥ 4`.
  5. `r_piso_quadrado` : para todo inteiro composto `n ≥ 4`,
       `25·n·(n - 1)⁴ ≤ r(n)²`  (isto é, `r(n) ≥ 5·√n·(n - 1)²`),
     com igualdade atingida exatamente em `n = p²`.
  6. `detector_gemeos` : para `n ≥ 5`,
       `g(n) = 0 ↔ Nat.Prime (n - 2) ∧ Nat.Prime n`.

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/PisoR.lean
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open Finset

namespace CosturaAdelica.PisoR

/-- Termo elementar de `r(n)` associado a um divisor `d`. -/
def termo (n d : ℕ) : ℤ :=
  (d : ℤ) * ((n : ℤ) ^ 2 - (n : ℤ) + 1 - (d : ℤ) ^ 2)

/-- Coeficiente `r(n) = 5 · ∑_{1 < d < n, d ∣ n} d · (n² - n + 1 - d²)` de `R(q)`. -/
def r (n : ℕ) : ℤ :=
  5 * ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), termo n d

/-- Detector de gêmeos `g(n) = r(n) + r(n - 2)` (coeficiente de `G(q) = (1 + q²) R(q)`). -/
def g (n : ℕ) : ℤ :=
  r n + r (n - 2)

/-- Para todo divisor próprio `1 < d < n`, `termo n d > 0`. -/
lemma termo_pos {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) : 0 < termo n d := by
  unfold termo
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  have hle : (d : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hsq : (d : ℤ) ^ 2 ≤ ((n : ℤ) - 1) ^ 2 := by nlinarith
  have hfac : (0 : ℤ) < (n : ℤ) ^ 2 - (n : ℤ) + 1 - (d : ℤ) ^ 2 := by nlinarith
  exact mul_pos hd_pos hfac

/-- `r(n) ≥ 0` para todo `n : ℕ`. -/
lemma r_nonneg (n : ℕ) : 0 ≤ r n := by
  unfold r
  have hsum : 0 ≤ ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), termo n d := by
    apply Finset.sum_nonneg
    intro d hd
    simp only [mem_filter] at hd
    exact le_of_lt (termo_pos hd.2.1 hd.2.2)
  linarith

/-- **Teorema 1:** `r(p) = 0` para todo primo `p`. -/
theorem r_primo {p : ℕ} (hp : Nat.Prime p) : r p = 0 := by
  unfold r
  have hfilt : p.divisors.filter (fun d => 1 < d ∧ d < p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd
    have hdiv : d ∣ p := Nat.dvd_of_mem_divisors hd
    rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | rfl <;> omega
  rw [hfilt, Finset.sum_empty, mul_zero]

/-- **Teorema 2:** `r(p²) = 5·p·(p² - 1)²` para todo primo `p`. -/
theorem r_quadrado_primo {p : ℕ} (hp : Nat.Prime p) :
    r (p ^ 2) = 5 * (p : ℤ) * ((p : ℤ) ^ 2 - 1) ^ 2 := by
  unfold r
  have hp2 : 1 < p := hp.one_lt
  have hfilt : (p ^ 2).divisors.filter (fun d => 1 < d ∧ d < p ^ 2) = {p} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd1, hdp2⟩
      rw [Nat.dvd_prime_pow hp] at hdvd
      rcases hdvd with ⟨i, hi, rfl⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · simp at hd1
      · simp
      · omega
    · rintro rfl
      refine ⟨⟨⟨d, by ring⟩, by positivity⟩, hp2, ?_⟩
      nlinarith
  rw [hfilt, Finset.sum_singleton]
  unfold termo
  push_cast
  ring

/-- **Teorema 3 (Fatoração em semiprimos):** para primos distintos `p ≠ q`,
`r(p·q) = 5·(p + q)·(p·q + 1 - p - q)·(p·q + 1 + p + q)`. -/
theorem r_semiprimo {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    r (p * q) = 5 * ((p : ℤ) + q) * ((p : ℤ) * q + 1 - p - q) * ((p : ℤ) * q + 1 + p + q) := by
  unfold r
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hfilt : (p * q).divisors.filter (fun d => 1 < d ∧ d < p * q) = {p, q} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd1, hdpq⟩
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
      rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl
      · rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
        · simp at hd1
        · right; ring
      · rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
        · left; ring
        · omega
    · rintro (rfl | rfl)
      · refine ⟨⟨dvd_mul_right d q, by positivity⟩, hp1, ?_⟩
        nlinarith
      · refine ⟨⟨dvd_mul_left d p, by positivity⟩, hq1, ?_⟩
        nlinarith
  rw [hfilt, Finset.sum_pair hne]
  unfold termo
  push_cast
  ring

/-- **Teorema 4:** `r(n) > 0` para todo inteiro composto `n ≥ 2`. -/
theorem r_pos_composto {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) : 0 < r n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp1 : 1 < p := hp.one_lt
  have hplt : p < n := by
    have hle := Nat.le_of_dvd (by omega) hpn
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hp hnp
    · exact hlt
  have hmem : p ∈ n.divisors.filter (fun d => 1 < d ∧ d < n) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hpn, by omega⟩, hp1, hplt⟩
  unfold r
  have hge : termo n p ≤ ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), termo n d :=
    Finset.single_le_sum (fun d hd => by
      simp only [mem_filter] at hd
      exact le_of_lt (termo_pos hd.2.1 hd.2.2)) hmem
  have hpos : 0 < termo n p := termo_pos hp1 hplt
  linarith

/-- Identidade algébrica auxiliar para o par complementar `(d, e)` com `d·e = n`, `d, e ≥ 2`. -/
private lemma piso_par_polinomial (d e : ℤ) (hd : 2 ≤ d) (he : 2 ≤ e) :
    (d * e) * (d * e - 1) ^ 4 ≤
      ((d + e) * ((d * e + 1) ^ 2 - (d + e) ^ 2)) ^ 2 := by
  set a : ℤ := d - 2
  set b : ℤ := e - 2
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hd_eq : d = a + 2 := by omega
  have he_eq : e = b + 2 := by omega
  rw [hd_eq, he_eq]
  suffices h : (0 : ℤ) ≤
      ((a + 2 + (b + 2)) * (((a + 2) * (b + 2) + 1) ^ 2 - (a + 2 + (b + 2)) ^ 2)) ^ 2 -
        ((a + 2) * (b + 2)) * ((a + 2) * (b + 2) - 1) ^ 4 by linarith
  ring_nf
  positivity

/-- **Teorema 5 (Piso Polinomial Exato):** para todo composto `n ≥ 2`,
`25 · n · (n - 1)⁴ ≤ r(n)²` (isto é, `r(n) ≥ 5 · √n · (n - 1)²`),
atingido com igualdade exata nos quadrados de primos `n = p²`. -/
theorem r_piso_quadrado {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    25 * (n : ℤ) * ((n : ℤ) - 1) ^ 4 ≤ (r n) ^ 2 := by
  obtain ⟨d, hd, hdn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hd1 : 1 < d := hd.one_lt
  have hdlt : d < n := by
    have hle := Nat.le_of_dvd (by omega) hdn
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hd hnp
    · exact hlt
  set e : ℕ := n / d
  have hde : d * e = n := Nat.mul_div_cancel' hdn
  have he1 : 1 < e := by nlinarith
  have helt : e < n := by nlinarith
  set S := n.divisors.filter (fun x => 1 < x ∧ x < n)
  have hnonneg : ∀ x ∈ S, 0 ≤ termo n x := fun x hx => by
    simp only [S, mem_filter] at hx
    exact le_of_lt (termo_pos hx.2.1 hx.2.2)
  have hd_mem : d ∈ S := by
    simp only [S, mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdn, by omega⟩, hd1, hdlt⟩
  have he_mem : e ∈ S := by
    simp only [S, mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨d, by linarith⟩, by omega⟩, he1, helt⟩
  by_cases hdeq : d = e
  · -- Caso `n = d²`: o único termo `d` já atinge `5·d·(n - 1)²`
    have hle : termo n d ≤ ∑ x ∈ S, termo n x := Finset.single_le_sum hnonneg hd_mem
    have hr_ge : 5 * termo n d ≤ r n := by unfold r; linarith
    have hn_eq : (n : ℤ) = (d : ℤ) ^ 2 := by
      have : n = d * d := by rw [← hde, ← hdeq]
      push_cast [this]; ring
    have htermo_eq : termo n d = (d : ℤ) * ((n : ℤ) - 1) ^ 2 := by
      unfold termo; rw [hn_eq]; ring
    have h0 : 0 ≤ 5 * ((d : ℤ) * ((n : ℤ) - 1) ^ 2) := by positivity
    have hr_ge' : 5 * ((d : ℤ) * ((n : ℤ) - 1) ^ 2) ≤ r n := by rwa [htermo_eq] at hr_ge
    have hsq : (5 * ((d : ℤ) * ((n : ℤ) - 1) ^ 2)) ^ 2 ≤ (r n) ^ 2 := by nlinarith
    calc 25 * (n : ℤ) * ((n : ℤ) - 1) ^ 4
        = (5 * ((d : ℤ) * ((n : ℤ) - 1) ^ 2)) ^ 2 := by rw [hn_eq]; ring
      _ ≤ (r n) ^ 2 := hsq
  · -- Caso `d ≠ e`: somamos os dois termos `d` e `e` em `S`
    have hsub : ({d, e} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hd_mem
      · exact he_mem
    have hle : termo n d + termo n e ≤ ∑ x ∈ S, termo n x := by
      calc termo n d + termo n e
          = ∑ x ∈ ({d, e} : Finset ℕ), termo n x := (Finset.sum_pair hdeq).symm
        _ ≤ ∑ x ∈ S, termo n x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnonneg x hx)
    have hr_ge : 5 * (termo n d + termo n e) ≤ r n := by unfold r; linarith
    have hn_eq : (n : ℤ) = (d : ℤ) * (e : ℤ) := by exact_mod_cast hde.symm
    have hpair_eq : termo n d + termo n e =
        ((d : ℤ) + (e : ℤ)) * (((d : ℤ) * (e : ℤ) + 1) ^ 2 - ((d : ℤ) + (e : ℤ)) ^ 2) := by
      unfold termo; rw [hn_eq]; ring
    have hpair_nonneg : 0 ≤ termo n d + termo n e := by
      linarith [termo_pos hd1 hdlt, termo_pos he1 helt]
    have hsq : (5 * (termo n d + termo n e)) ^ 2 ≤ (r n) ^ 2 := by nlinarith
    have hpoly := piso_par_polinomial (d : ℤ) (e : ℤ) (by omega) (by omega)
    calc 25 * (n : ℤ) * ((n : ℤ) - 1) ^ 4
        = 25 * ((d : ℤ) * (e : ℤ) * ((d : ℤ) * (e : ℤ) - 1) ^ 4) := by rw [hn_eq]; ring
      _ ≤ 25 * (((d : ℤ) + (e : ℤ)) * (((d : ℤ) * (e : ℤ) + 1) ^ 2 - ((d : ℤ) + (e : ℤ)) ^ 2)) ^ 2 := by
          linarith
      _ = (5 * (termo n d + termo n e)) ^ 2 := by rw [hpair_eq]; ring
      _ ≤ (r n) ^ 2 := hsq

/-- **Teorema 6 (Detector de Gêmeos):** para `n ≥ 5`,
`g(n) = r(n) + r(n - 2) = 0` se e somente se `(n - 2, n)` é um par de primos gêmeos. -/
theorem detector_gemeos {n : ℕ} (hn : 5 ≤ n) :
    g n = 0 ↔ Nat.Prime (n - 2) ∧ Nat.Prime n := by
  unfold g
  constructor
  · intro hg
    have hr1 : 0 ≤ r n := r_nonneg n
    have hr2 : 0 ≤ r (n - 2) := r_nonneg (n - 2)
    have h1 : r n = 0 := by linarith
    have h2 : r (n - 2) = 0 := by linarith
    constructor
    · by_contra hnp
      have := r_pos_composto (by omega : 2 ≤ n - 2) hnp
      linarith
    · by_contra hnp
      have := r_pos_composto (by omega : 2 ≤ n) hnp
      linarith
  · rintro ⟨hp2, hp⟩
    rw [r_primo hp, r_primo hp2, add_zero]

#print axioms r_primo
#print axioms r_quadrado_primo
#print axioms r_semiprimo
#print axioms r_pos_composto
#print axioms r_piso_quadrado
#print axioms detector_gemeos

end CosturaAdelica.PisoR
