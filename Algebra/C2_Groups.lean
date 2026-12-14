import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Order.Int.LeastGreatest
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option linter.style.emptyLine false

/-!
# Capítulo 2 · Secção 4 — Grupos cíclicos

Formalizacao das demonstracoes de exercícios do livro "Algebra" de Michael Artin

* `orderOf a` é a ordem de `a`. Por convenção, vale 0 se a ordem for infinita.
* `Subgroup.zpowers g` é o subgrupo gerado por `g`, com expoentes em ℤ.
* `Nat.card H` conta os elementos de um grupo finito `H`.
-/

namespace Chapter02
-- Seja S um conjunto. Prove que a lei de composicao ab = a para ∀ a,b ∈ S é associativa --
theorem ex_1_1
    (S : Type) [Mul S]
    (h : ∀ a b : S, a * b = a) :
    ∀ a b c: S, a*(b*c) = (a*b)*c := by

  intro a b c
  rw[h b c]
  rw[h a b]
  rw[h a c]

  /- ex_1_3 Seja s: N+ -> N+ tal que s[n] = n+1 prove que  s nao tem inversos direitos
  e infinitos inversos esquerdos -/
def s (n : ℕ+) : ℕ+ := n + 1
theorem no_right_inverse :
    ¬ (∃ r : ℕ+ → ℕ+, ∀ n : ℕ+, s (r n) = n) := by
  intro h
  obtain ⟨r, hr⟩ := h

  have h1 := hr 1 -- assumir que existe inverso direito --
  unfold s at h1 -- tbm possivel usar rw[s] at h1 --

  -- #check PNat.lt_add_left
  have h2 : r 1 + 1 > 1 := by -- provar que r(1) + 1 > 1
    exact PNat.lt_add_left 1 (r 1)

  rw[h1] at h2
  contradiction

def l (k n : ℕ+) : ℕ+ := if n ≥ 2 then n - 1 else k

theorem t_aux_1 :
    ∀ k n : ℕ+, l k (s n) = n := by
  sorry

theorem t_aux_2 :
    Function.Injective l := by
  sorry


theorem inf_left_inverse :
    Set.Infinite {f : ℕ+ → ℕ+ | ∀ n : ℕ+, l (s n) = n} := by
  /- TODO: l(s(n)) = n -> l(n+1) = n -> l(m) = m-1, para m >= 2 e l(m) = k para m = 1 com m = n+1
    criar funcao l que tem argumentos k e n;
    provar que l é inversa esquerda para qlq k (t_aux_1)
    provar que a aplicacao k -> l(k,n) é injetiva (t_aux_2)
  -/

  sorry





variable {G : Type*} [Group G]

/-- **4.1.** Se a tem ordem 7 e a³ comuta com b, então a comuta com b. -/
theorem exercise_4_1 (a b : G) (ha : orderOf a = 7)
    (h : a ^ 3 * b = b * a ^ 3) : a * b = b * a := by
  have ha7 : a ^ 7 = 1 := by
    simpa only [ha] using pow_orderOf_eq_one a
  -- Como 3 · 5 = 7 · 2 + 1, a quinta potência de a³ é o próprio a.
  have recover : (a ^ 3) ^ 5 = a := by
    calc
      (a ^ 3) ^ 5 = a ^ (3 * 5 : ℕ) := (pow_mul a 3 5).symm
      _ = a ^ (7 * 2 + 1 : ℕ) := by rfl
      _ = (a ^ 7) ^ 2 * a := by rw [pow_succ, pow_mul]
      _ = a := by rw [ha7, one_pow, one_mul]
  -- Cada potencia de a³ tambem comuta com b.
    -- Demonstramos por inducao quw qualquer
  -- potencia de a³ comuta com b.
  have hpow (n : ℕ) :
      (a ^ 3) ^ n * b = b * (a ^ 3) ^ n := by
    induction n with
    | zero =>
      -- Caso base: n = 0
      rw [pow_zero, one_mul, mul_one]
    | succ n ih =>
      -- Hipotese de indução: ih
      -- Demonstrar a propriedade para n + 1
      calc
        (a ^ 3) ^ (n + 1) * b
            = ((a ^ 3) ^ n * a ^ 3) * b := by rw [pow_succ]
        _ = (a ^ 3) ^ n * (a ^ 3 * b) := by rw [mul_assoc]
        _ = (a ^ 3) ^ n * (b * a ^ 3) := by rw [h]
        _ = ((a ^ 3) ^ n * b) * a ^ 3 := by rw [mul_assoc]
        _ = (b * (a ^ 3) ^ n) * a ^ 3 := by rw [ih]
        _ = b * ((a ^ 3) ^ n * a ^ 3) := by rw [mul_assoc]
        _ = b * (a ^ 3) ^ (n + 1) := by rw [pow_succ (a^3) n]
  -- Aplicamos o resultado para n = 5.
  simpa only [recover] using hpow 5

/-- **4.2(a).** Para n positivo, as raízes n-ésimas da unidade formam
um subgrupo cíclico de ℂˣ de ordem n. -/
theorem exercise_4_2a (n : ℕ) (hn : 0 < n) :
    IsCyclic (rootsOfUnity n ℂ) ∧ Nat.card (rootsOfUnity n ℂ) = n := by
  let : NeZero n := ⟨hn.ne'⟩
  -- Escolhemos uma raiz primitiva e vemo-la como elemento de ℂˣ.
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn.ne'
  let ζ : ℂˣ := (hω.isUnit hn.ne').unit
  have hζ : IsPrimitiveRoot ζ n := hω.isUnit_unit hn.ne'

  -- Por definicaoo, rootsOfUnity n ℂ é o subgrupo dos z ∈ ℂˣ com zⁿ = 1.
  -- Logo, contém ζ e todas as suas potências inteiras.
  have hsub : Subgroup.zpowers ζ ≤ rootsOfUnity n ℂ :=
    Subgroup.zpowers_le_of_mem ((mem_rootsOfUnity n ζ).mpr hζ.pow_eq_one)
  -- A ordem de ζ é n, por isso o subgrupo gerado por ζ tem n elementos.
  have hcard : Nat.card (Subgroup.zpowers ζ) = n := by
    rw [Nat.card_zpowers, ← hζ.eq_orderOf]

  -- O polinómio Xⁿ − 1 tem no máximo n raízes. Já encontrámos n.
  have hgen : Subgroup.zpowers ζ = rootsOfUnity n ℂ := by
    apply Subgroup.eq_of_le_of_card_ge hsub
    rw [hcard]
    exact card_rootsOfUnity ℂ n
  constructor
  · exact (rootsOfUnity n ℂ).isCyclic_iff_exists_zpowers_eq.mpr ⟨ζ, hgen⟩
  · rw [← hgen, hcard]

/-- **4.3.** Os produtos ab e ba tem a mesma ordem, mesmo que seja infinita. -/
theorem exercise_4_3 (a b : G) : orderOf (a * b) = orderOf (b * a) := by
  -- Basta mostrar que os mesmos expoentes naturais dão a identidade.
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  -- A associatividade dá (ab)ⁿ a = a (ba)ⁿ. Cancelamos a em cada sentido.
  constructor
  · intro h
    apply mul_left_cancel (a := a)
    rw [← mul_pow_mul, h, one_mul, mul_one]
  · intro h
    apply mul_right_cancel (b := a)
    rw [mul_pow_mul, h, mul_one, one_mul]

/-! ### 4.5 — Subgrupos de um grupo cíclico -/

/-- Todo o subgrupo aditivo de ℤ é da forma dℤ. -/
private theorem int_subgroup (A : AddSubgroup ℤ) :
    ∃ d : ℤ, AddSubgroup.zmultiples d = A := by
  by_cases h : ∃ d : ℤ, d ∈ A ∧ 0 < d
  · -- Escolhemos o menor elemento positivo de A.
    obtain ⟨d, ⟨hd, hdpos⟩, hmin⟩ :=
      Int.exists_least_of_bdd (P := fun z => z ∈ A ∧ 0 < z)
        ⟨0, fun _ hz => hz.2.le⟩ h
    -- Como d ∈ A, temos dℤ ⊆ A. Provamos agora a inclusão inversa.
    refine ⟨d, le_antisymm (AddSubgroup.zmultiples_le.mpr hd) ?_⟩
    intro k hk
    -- O resto r = k − d · (k / d) ainda pertence a A.
    have hr : k % d ∈ A := by
      rw [Int.emod_def]
      apply A.sub_mem hk
      rw [mul_comm]
      simpa only [zsmul_eq_mul, Int.cast_id] using A.zsmul_mem hd (k / d)
    -- Como 0 ≤ r < d, um resto positivo contrariaria a escolha de d.
    have hr0 : k % d = 0 := by
      by_contra hne
      have hrpos : 0 < k % d := lt_of_le_of_ne (Int.emod_nonneg k hdpos.ne') (Ne.symm hne)
      exact (Int.emod_lt_of_pos k hdpos).not_ge (hmin _ ⟨hr, hrpos⟩)
    exact Int.mem_zmultiples_iff.mpr (Int.dvd_of_emod_eq_zero hr0)
  · -- Sem elementos positivos, A também não pode conter um inteiro negativo.
    refine ⟨0, le_antisymm (AddSubgroup.zmultiples_le.mpr A.zero_mem) ?_⟩
    intro k hk
    rcases lt_trichotomy k 0 with hneg | hzero | hpos
    · exact (h ⟨-k, A.neg_mem hk, neg_pos.mpr hneg⟩).elim
    · rw [hzero]
      exact (AddSubgroup.zmultiples (0 : ℤ)).zero_mem
    · exact (h ⟨k, hk, hpos⟩).elim

/-- **4.5.** Todo o subgrupo de um grupo cíclico é cíclico. -/
theorem exercise_4_5 [IsCyclic G] (H : Subgroup G) : IsCyclic H := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  -- Os expoentes k tais que gᵏ ∈ H formam um subgrupo aditivo de ℤ.
  let A : AddSubgroup ℤ := {
    carrier := {k : ℤ | g ^ k ∈ H}
    zero_mem' := by
      change g ^ (0 : ℤ) ∈ H
      rw [zpow_zero]
      exact H.one_mem
    add_mem' := by
      intro i j hi hj
      change g ^ (i + j) ∈ H
      rw [zpow_add]
      exact H.mul_mem hi hj
    neg_mem' := by
      intro i hi
      change g ^ (-i) ∈ H
      rw [zpow_neg]
      exact H.inv_mem hi
  }
  -- Se A = dℤ, então gᵈ pertence a H e gera H.
  obtain ⟨d, hd⟩ := int_subgroup A
  have hdH : g ^ d ∈ H := by
    change d ∈ A
    rw [← hd]
    exact Int.mem_zmultiples_iff.mpr (dvd_refl d)
  apply H.isCyclic_iff_exists_zpowers_eq.mpr
  refine ⟨g ^ d, le_antisymm (Subgroup.zpowers_le_of_mem hdH) ?_⟩
  intro x hx
  -- Escrevemos x = gᵏ. Como k ∈ A, existe m tal que k = d · m.
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  have hk : k ∈ A := hx
  rw [← hd, Int.mem_zmultiples_iff] at hk
  obtain ⟨m, hm⟩ := hk
  -- Assim, x = g^(d · m) = (gᵈ)ᵐ.
  exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [hm, zpow_mul]⟩

/-! ### 4.7 — Um subgrupo com quatro elementos -/

/-- Um elemento de ordem 2 é diferente da identidade e é o seu próprio inverso. -/
private theorem order_two_properties (z : G) (hz : orderOf z = 2) :
    z ≠ 1 ∧ z * z = 1 ∧ z⁻¹ = z := by
  have hne : z ≠ 1 := by
    intro heq
    have h1 : orderOf z = 1 := orderOf_eq_one_iff.mpr heq
    rw [hz] at h1
    exact (by decide : (2 : ℕ) ≠ 1) h1
  have hsquare : z * z = 1 := by
    simpa only [hz, pow_two] using pow_orderOf_eq_one z
  exact ⟨hne, hsquare, (eq_inv_of_mul_eq_one_left hsquare).symm⟩

/-- **4.7.** Se x, y e xy têm ordem 2, então {1, x, y, xy} é um subgrupo de ordem 4. -/
theorem exercise_4_7 (x y : G) (hx : orderOf x = 2) (hy : orderOf y = 2)
    (hxy : orderOf (x * y) = 2) :
    ∃ H : Subgroup G, (H : Set G) = {1, x, y, x * y} ∧ Nat.card H = 4 := by
  obtain ⟨hx1, hxx, hxi⟩ := order_two_properties x hx
  obtain ⟨hy1, hyy, hyi⟩ := order_two_properties y hy
  obtain ⟨hxy1, _, hxyi⟩ := order_two_properties (x * y) hxy

  -- Inverter o produto troca a ordem dos fatores. Logo, yx = xy.
  have hyx : y * x = x * y := by
    calc
      y * x = y⁻¹ * x⁻¹ := by rw [hyi, hxi]
      _ = (x * y)⁻¹ := (mul_inv_rev x y).symm
      _ = x * y := hxyi
  have hxxy : x * (x * y) = y := by rw [← mul_assoc, hxx, one_mul]
  have hyxy : y * (x * y) = x := by rw [← mul_assoc, hyx, mul_assoc, hyy, mul_one]

  let S : Set G := {1, x, y, x * y}
  have memS (z : G) : z ∈ S ↔ z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]

  -- Multiplicar à esquerda por x ou por y envia cada elemento de S para S.
  have xS (z : G) (hz : z ∈ S) : x * z ∈ S := by
    rcases (memS z).mp hz with rfl | rfl | rfl | rfl <;> simp [S, hxx, hxxy]
  have yS (z : G) (hz : z ∈ S) : y * z ∈ S := by
    rcases (memS z).mp hz with rfl | rfl | rfl | rfl <;> simp [S, hyx, hyy, hyxy]

  -- Para multiplicar por xy, basta multiplicar primeiro por y e depois por x.
  let H : Subgroup G := {
    carrier := S
    one_mem' := by simp [S]
    mul_mem' := by
      intro u v hu hv
      rcases (memS u).mp hu with rfl | rfl | rfl | rfl
      · rw [one_mul]
        exact hv
      · exact xS v hv
      · exact yS v hv
      · rw [mul_assoc]
        exact xS (y * v) (yS v hv)
    inv_mem' := by
      intro z hz
      rcases (memS z).mp hz with rfl | rfl | rfl | rfl <;> simp [S, hxi, hyi, hxyi]
  }
  refine ⟨H, rfl, ?_⟩

  -- Os tres elementos x, y e xy sao diferentes de 1. Faltam tres comparacoes.
  have hne : x ≠ y := by
    intro heq
    apply hxy1
    rw [heq, hyy]
  have hxne : x ≠ x * y := fun h => hy1 (mul_eq_left.mp h.symm)
  have hyne : y ≠ x * y := fun h => hx1 (mul_eq_right.mp h.symm)
  change S.ncard = 4
  exact Set.ncard_eq_four.mpr
    ⟨1, x, y, x * y, hx1.symm, hy1.symm, hxy1.symm, hne, hxne, hyne, rfl⟩

end Chapter02
