import FiniteNames

/-!
# Internal formulas, the internal satisfaction relation and internal elementarity

Formulas are coded by sets of the model; variables are named by elements of
`omega V` (possibly nonstandard, as are the codes themselves).  The satisfaction
relation `Sat M φ` is defined by well-founded recursion inside the model along
the immediate-subformula relation on `Form V`.
-/

set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Numerals -/

/-- The standard natural numbers of the model. -/
def num : Nat → V
  | 0 => ∅
  | n+1 => succ (num n)

@[simp] theorem num_zero : (num 0 : V) = ∅ := rfl
theorem num_succ (n : Nat) : (num (n+1) : V) = succ (num n) := rfl

theorem num_mem_omega (n : Nat) : (num n : V) ∈ omega V := by
  induction n with
  | zero => exact empty_mem_omega
  | succ n ih => exact succ_mem_omega ih

theorem num_lt {m n : Nat} (h : m < n) : (num m : V) ∈ (num n : V) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact mem_succ.mpr (.inl (ih h))
    · exact self_mem_succ _

theorem num_inj {m n : Nat} (h : (num m : V) = num n) : m = n := by
  rcases Nat.lt_trichotomy m n with l | e | l
  · have := num_lt (V := V) l
    rw [h] at this
    exact (mem_not_self _ this).elim
  · exact e
  · have := num_lt (V := V) l
    rw [h] at this
    exact (mem_not_self _ this).elim

@[simp] theorem num_eq_num {m n : Nat} : (num m : V) = num n ↔ m = n :=
  ⟨num_inj, fun e => e ▸ rfl⟩

@[simp] theorem empty_eq_num {n : Nat} : (∅ : V) = num n ↔ 0 = n :=
  num_eq_num (m := 0)

@[simp] theorem num_eq_empty {n : Nat} : (num n : V) = ∅ ↔ n = 0 :=
  num_eq_num (n := 0)

theorem num_ne {m n : Nat} (h : m ≠ n) : (num m : V) ≠ num n :=
  fun e => h (num_inj e)

/-! ## Codes of formulas -/

def cEq (i j : V) : V := op ∅ (op i j)
def cMem (i j : V) : V := op (num 1) (op i j)
def cNeg (a : V) : V := op (num 2) a
def cAnd (a b : V) : V := op (num 3) (op a b)
/-- `∀ x_i . a` -/
def cAll (i a : V) : V := op (num 4) (op i a)

section
variable {Γ : Ctx V} {u v : Γ.I → V}
theorem cEq_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => cEq (u i) (v i)) :=
  op_df (.par _) (op_df hu hv)
theorem cMem_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => cMem (u i) (v i)) :=
  op_df (.par _) (op_df hu hv)
theorem cNeg_df (hu : DT Γ u) : DT Γ (fun i => cNeg (u i)) :=
  op_df (.par _) hu
theorem cAnd_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => cAnd (u i) (v i)) :=
  op_df (.par _) (op_df hu hv)
theorem cAll_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => cAll (u i) (v i)) :=
  op_df (.par _) (op_df hu hv)
end

section
variable {i j k l a b c d : V}

@[simp] theorem cEq_inj : cEq i j = cEq k l ↔ i = k ∧ j = l := by
  simp [cEq, op_inj_iff]
@[simp] theorem cMem_inj : cMem i j = cMem k l ↔ i = k ∧ j = l := by
  simp [cMem, op_inj_iff]
@[simp] theorem cNeg_inj : cNeg a = cNeg b ↔ a = b := by
  simp [cNeg, op_inj_iff]
@[simp] theorem cAnd_inj : cAnd a b = cAnd c d ↔ a = c ∧ b = d := by
  simp [cAnd, op_inj_iff]
@[simp] theorem cAll_inj : cAll i a = cAll j b ↔ i = j ∧ a = b := by
  simp [cAll, op_inj_iff]

@[simp] theorem cEq_ne_cMem : cEq i j ≠ cMem k l := by simp [cEq, cMem, op_inj_iff]
@[simp] theorem cEq_ne_cNeg : cEq i j ≠ cNeg a := by simp [cEq, cNeg, op_inj_iff]
@[simp] theorem cEq_ne_cAnd : cEq i j ≠ cAnd a b := by simp [cEq, cAnd, op_inj_iff]
@[simp] theorem cEq_ne_cAll : cEq i j ≠ cAll k a := by simp [cEq, cAll, op_inj_iff]
@[simp] theorem cMem_ne_cEq : cMem i j ≠ cEq k l := by simp [cEq, cMem, op_inj_iff]
@[simp] theorem cMem_ne_cNeg : cMem i j ≠ cNeg a := by simp [cMem, cNeg, op_inj_iff]
@[simp] theorem cMem_ne_cAnd : cMem i j ≠ cAnd a b := by simp [cMem, cAnd, op_inj_iff]
@[simp] theorem cMem_ne_cAll : cMem i j ≠ cAll k a := by simp [cMem, cAll, op_inj_iff]
@[simp] theorem cNeg_ne_cEq : cNeg a ≠ cEq i j := by simp [cEq, cNeg, op_inj_iff]
@[simp] theorem cNeg_ne_cMem : cNeg a ≠ cMem i j := by simp [cMem, cNeg, op_inj_iff]
@[simp] theorem cNeg_ne_cAnd : cNeg a ≠ cAnd c d := by simp [cNeg, cAnd, op_inj_iff]
@[simp] theorem cNeg_ne_cAll : cNeg a ≠ cAll i b := by simp [cNeg, cAll, op_inj_iff]
@[simp] theorem cAnd_ne_cEq : cAnd a b ≠ cEq i j := by simp [cEq, cAnd, op_inj_iff]
@[simp] theorem cAnd_ne_cMem : cAnd a b ≠ cMem i j := by simp [cMem, cAnd, op_inj_iff]
@[simp] theorem cAnd_ne_cNeg : cAnd a b ≠ cNeg c := by simp [cNeg, cAnd, op_inj_iff]
@[simp] theorem cAnd_ne_cAll : cAnd a b ≠ cAll i c := by simp [cAnd, cAll, op_inj_iff]
@[simp] theorem cAll_ne_cEq : cAll k a ≠ cEq i j := by simp [cEq, cAll, op_inj_iff]
@[simp] theorem cAll_ne_cMem : cAll k a ≠ cMem i j := by simp [cMem, cAll, op_inj_iff]
@[simp] theorem cAll_ne_cNeg : cAll i a ≠ cNeg b := by simp [cNeg, cAll, op_inj_iff]
@[simp] theorem cAll_ne_cAnd : cAll i a ≠ cAnd b c := by simp [cAnd, cAll, op_inj_iff]
end

/-! ## The set of formula codes -/

theorem mem_un_repl2 {A B x : V} {f : V → V → V} (df : T₂ f) :
    x ∈ un (repl A (fun a => repl B (fun b => f a b))) ↔
      ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ x = f a b := by
  have d1 : T₁ (fun a => repl B (fun b => f a b)) := by definable
  rw [mem_un]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨a, ha, rfl⟩ := (mem_repl d1).mp hy
    have d2 : T₁ (fun b => f a b) := by definable
    obtain ⟨b, hb, rfl⟩ := (mem_repl d2).mp hx
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have d2 : T₁ (fun b => f a b) := by definable
    exact ⟨_, (mem_repl d1).mpr ⟨a, ha, rfl⟩, (mem_repl d2).mpr ⟨b, hb, rfl⟩⟩

/-- The atomic formulas. -/
def formAtoms (V : Type) [ZF V] : V :=
  bin (un (repl (omega V) (fun i => repl (omega V) (fun j => cEq i j))))
      (un (repl (omega V) (fun i => repl (omega V) (fun j => cMem i j))))

/-- One round of closing under the connectives. -/
def formStep (L : V) : V :=
  bin (bin L (repl L cNeg))
      (bin (un (repl L (fun a => repl L (fun b => cAnd a b))))
           (un (repl (omega V) (fun i => repl L (fun a => cAll i a)))))

def formLevels (V : Type) [ZF V] : V := omegaRec (formAtoms V) formStep

/-- The set of (codes of) formulas: the least set containing the atomic formulas
`cEq i j`, `cMem i j` (`i, j ∈ ω`) and closed under `cNeg`, `cAnd`, `cAll i` (`i ∈ ω`). -/
def Form (V : Type) [ZF V] : V := un (repl (omega V) (fun n => app (formLevels V) n))

theorem formStep_df {Γ : Ctx V} {u : Γ.I → V} (hu : DT Γ u) :
    DT Γ (fun i => formStep (u i)) := by
  unfold formStep
  definable

theorem defFormStep : T₁ (formStep (V := V)) := by definable

theorem mem_formAtoms {x : V} : x ∈ formAtoms V ↔
    (∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ x = cEq i j) ∨
    (∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ x = cMem i j) := by
  unfold formAtoms
  rw [mem_bin, mem_un_repl2 (f := cEq) (by definable), mem_un_repl2 (f := cMem) (by definable)]

theorem mem_formStep {x L : V} : x ∈ formStep L ↔
    x ∈ L ∨ (∃ a, a ∈ L ∧ x = cNeg a) ∨ (∃ a, a ∈ L ∧ ∃ b, b ∈ L ∧ x = cAnd a b) ∨
    (∃ i, i ∈ omega V ∧ ∃ a, a ∈ L ∧ x = cAll i a) := by
  unfold formStep
  rw [mem_bin, mem_bin, mem_bin, mem_un_repl2 (f := cAnd) (by definable),
    mem_un_repl2 (f := cAll) (by definable), mem_repl (f := cNeg) (by definable)]
  constructor
  · rintro ((h | h) | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rintro (h | h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem formLevels_zero : app (formLevels V) ∅ = formAtoms V :=
  omegaRec_zero defFormStep

theorem formLevels_succ {n : V} (hn : n ∈ omega V) :
    app (formLevels V) (succ n) = formStep (app (formLevels V) n) :=
  omegaRec_succ defFormStep hn

theorem mem_Form {x : V} : x ∈ Form V ↔ ∃ n, n ∈ omega V ∧ x ∈ app (formLevels V) n := by
  have d : T₁ (fun n : V => app (formLevels V) n) := by definable
  unfold Form
  rw [mem_un]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl d).mp hy
    exact ⟨n, hn, hx⟩
  · rintro ⟨n, hn, hx⟩
    exact ⟨_, (mem_repl d).mpr ⟨n, hn, rfl⟩, hx⟩

theorem formLevels_mono {n : V} (hn : n ∈ omega V) :
    ∀ m, m ∈ n → app (formLevels V) m ⊆ app (formLevels V) n := by
  refine omega_induction
    (fun n => ∀ m, m ∈ n → app (formLevels V) m ⊆ app (formLevels V) n) (by definable) ?_ ?_ n hn
  · intro m hm
    exact (not_mem_empty m hm).elim
  · intro n hn ih m hm x hx
    rw [formLevels_succ hn, mem_formStep]
    rcases mem_succ.mp hm with h | rfl
    · exact .inl (ih m h x hx)
    · exact .inl hx

theorem cEq_mem_Form {i j : V} (hi : i ∈ omega V) (hj : j ∈ omega V) : cEq i j ∈ Form V :=
  mem_Form.mpr ⟨∅, empty_mem_omega, by
    rw [formLevels_zero, mem_formAtoms]; exact .inl ⟨i, hi, j, hj, rfl⟩⟩

theorem cMem_mem_Form {i j : V} (hi : i ∈ omega V) (hj : j ∈ omega V) : cMem i j ∈ Form V :=
  mem_Form.mpr ⟨∅, empty_mem_omega, by
    rw [formLevels_zero, mem_formAtoms]; exact .inr ⟨i, hi, j, hj, rfl⟩⟩

theorem cNeg_mem_Form {a : V} (ha : a ∈ Form V) : cNeg a ∈ Form V := by
  obtain ⟨n, hn, h⟩ := mem_Form.mp ha
  refine mem_Form.mpr ⟨succ n, succ_mem_omega hn, ?_⟩
  rw [formLevels_succ hn, mem_formStep]
  exact .inr (.inl ⟨a, h, rfl⟩)

theorem cAnd_mem_Form {a b : V} (ha : a ∈ Form V) (hb : b ∈ Form V) : cAnd a b ∈ Form V := by
  obtain ⟨m, hm, h⟩ := mem_Form.mp ha
  obtain ⟨n, hn, k⟩ := mem_Form.mp hb
  have key : ∀ l, l ∈ omega V → a ∈ app (formLevels V) l → b ∈ app (formLevels V) l →
      cAnd a b ∈ Form V := by
    intro l hl h1 h2
    refine mem_Form.mpr ⟨succ l, succ_mem_omega hl, ?_⟩
    rw [formLevels_succ hl, mem_formStep]
    exact .inr (.inr (.inl ⟨a, h1, b, h2, rfl⟩))
  rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with l | rfl | l
  · exact key n hn (formLevels_mono hn m l a h) k
  · exact key m hm h k
  · exact key m hm h (formLevels_mono hm n l b k)

theorem cAll_mem_Form {i a : V} (hi : i ∈ omega V) (ha : a ∈ Form V) : cAll i a ∈ Form V := by
  obtain ⟨n, hn, h⟩ := mem_Form.mp ha
  refine mem_Form.mpr ⟨succ n, succ_mem_omega hn, ?_⟩
  rw [formLevels_succ hn, mem_formStep]
  exact .inr (.inr (.inr ⟨i, hi, a, h, rfl⟩))

/-- Induction on internal formulas, for definable predicates. -/
theorem Form.induction (p : V → Prop) (dp : D₁ p)
    (hEq : ∀ i j, i ∈ omega V → j ∈ omega V → p (cEq i j))
    (hMem : ∀ i j, i ∈ omega V → j ∈ omega V → p (cMem i j))
    (hNeg : ∀ a, a ∈ Form V → p a → p (cNeg a))
    (hAnd : ∀ a b, a ∈ Form V → b ∈ Form V → p a → p b → p (cAnd a b))
    (hAll : ∀ i a, i ∈ omega V → a ∈ Form V → p a → p (cAll i a)) :
    ∀ φ, φ ∈ Form V → p φ := by
  have key : ∀ n, n ∈ omega V → ∀ x, x ∈ app (formLevels V) n → p x := by
    refine omega_induction (fun n => ∀ x, x ∈ app (formLevels V) n → p x) (by definable) ?_ ?_
    · intro x hx
      rw [formLevels_zero, mem_formAtoms] at hx
      rcases hx with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      · exact hEq i j hi hj
      · exact hMem i j hi hj
    · intro n hn ih x hx
      have inF : ∀ a, a ∈ app (formLevels V) n → a ∈ Form V :=
        fun a ha => mem_Form.mpr ⟨n, hn, ha⟩
      rw [formLevels_succ hn, mem_formStep] at hx
      rcases hx with h | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ | ⟨i, hi, a, ha, rfl⟩
      · exact ih x h
      · exact hNeg a (inF a ha) (ih a ha)
      · exact hAnd a b (inF a ha) (inF b hb) (ih a ha) (ih b hb)
      · exact hAll i a hi (inF a ha) (ih a ha)
  intro φ hφ
  obtain ⟨n, hn, h⟩ := mem_Form.mp hφ
  exact key n hn φ h

/-- Case distinction on an internal formula. -/
theorem Form.cases {φ : V} (h : φ ∈ Form V) :
    (∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ φ = cEq i j) ∨
    (∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ φ = cMem i j) ∨
    (∃ a, a ∈ Form V ∧ φ = cNeg a) ∨
    (∃ a, a ∈ Form V ∧ ∃ b, b ∈ Form V ∧ φ = cAnd a b) ∨
    (∃ i, i ∈ omega V ∧ ∃ a, a ∈ Form V ∧ φ = cAll i a) := by
  refine Form.induction (fun φ =>
    (∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ φ = cEq i j) ∨
    (∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ φ = cMem i j) ∨
    (∃ a, a ∈ Form V ∧ φ = cNeg a) ∨
    (∃ a, a ∈ Form V ∧ ∃ b, b ∈ Form V ∧ φ = cAnd a b) ∨
    (∃ i, i ∈ omega V ∧ ∃ a, a ∈ Form V ∧ φ = cAll i a)) (by definable) ?_ ?_ ?_ ?_ ?_ φ h
  · exact fun i j hi hj => .inl ⟨i, hi, j, hj, rfl⟩
  · exact fun i j hi hj => .inr (.inl ⟨i, hi, j, hj, rfl⟩)
  · exact fun a ha _ => .inr (.inr (.inl ⟨a, ha, rfl⟩))
  · exact fun a b ha hb _ _ => .inr (.inr (.inr (.inl ⟨a, ha, b, hb, rfl⟩)))
  · exact fun i a hi ha _ => .inr (.inr (.inr (.inr ⟨i, hi, a, ha, rfl⟩)))

theorem cEq_mem_Form_iff {i j : V} : cEq i j ∈ Form V ↔ i ∈ omega V ∧ j ∈ omega V := by
  refine ⟨fun h => ?_, fun h => cEq_mem_Form h.1 h.2⟩
  rcases Form.cases h with ⟨k, hk, l, hl, e⟩ | ⟨k, hk, l, hl, e⟩ | ⟨a, ha, e⟩ |
    ⟨a, ha, b, hb, e⟩ | ⟨k, hk, a, ha, e⟩
  · obtain ⟨rfl, rfl⟩ := cEq_inj.mp e
    exact ⟨hk, hl⟩
  · exact (cEq_ne_cMem e).elim
  · exact (cEq_ne_cNeg e).elim
  · exact (cEq_ne_cAnd e).elim
  · exact (cEq_ne_cAll e).elim

theorem cMem_mem_Form_iff {i j : V} : cMem i j ∈ Form V ↔ i ∈ omega V ∧ j ∈ omega V := by
  refine ⟨fun h => ?_, fun h => cMem_mem_Form h.1 h.2⟩
  rcases Form.cases h with ⟨k, hk, l, hl, e⟩ | ⟨k, hk, l, hl, e⟩ | ⟨a, ha, e⟩ |
    ⟨a, ha, b, hb, e⟩ | ⟨k, hk, a, ha, e⟩
  · exact (cMem_ne_cEq e).elim
  · obtain ⟨rfl, rfl⟩ := cMem_inj.mp e
    exact ⟨hk, hl⟩
  · exact (cMem_ne_cNeg e).elim
  · exact (cMem_ne_cAnd e).elim
  · exact (cMem_ne_cAll e).elim

theorem cNeg_mem_Form_iff {a : V} : cNeg a ∈ Form V ↔ a ∈ Form V := by
  refine ⟨fun h => ?_, cNeg_mem_Form⟩
  rcases Form.cases h with ⟨k, hk, l, hl, e⟩ | ⟨k, hk, l, hl, e⟩ | ⟨c, hc, e⟩ |
    ⟨c, hc, b, hb, e⟩ | ⟨k, hk, c, hc, e⟩
  · exact (cNeg_ne_cEq e).elim
  · exact (cNeg_ne_cMem e).elim
  · obtain rfl := cNeg_inj.mp e
    exact hc
  · exact (cNeg_ne_cAnd e).elim
  · exact (cNeg_ne_cAll e).elim

theorem cAnd_mem_Form_iff {a b : V} : cAnd a b ∈ Form V ↔ a ∈ Form V ∧ b ∈ Form V := by
  refine ⟨fun h => ?_, fun h => cAnd_mem_Form h.1 h.2⟩
  rcases Form.cases h with ⟨k, hk, l, hl, e⟩ | ⟨k, hk, l, hl, e⟩ | ⟨c, hc, e⟩ |
    ⟨c, hc, d, hd, e⟩ | ⟨k, hk, c, hc, e⟩
  · exact (cAnd_ne_cEq e).elim
  · exact (cAnd_ne_cMem e).elim
  · exact (cAnd_ne_cNeg e).elim
  · obtain ⟨rfl, rfl⟩ := cAnd_inj.mp e
    exact ⟨hc, hd⟩
  · exact (cAnd_ne_cAll e).elim

theorem cAll_mem_Form_iff {i a : V} : cAll i a ∈ Form V ↔ i ∈ omega V ∧ a ∈ Form V := by
  refine ⟨fun h => ?_, fun h => cAll_mem_Form h.1 h.2⟩
  rcases Form.cases h with ⟨k, hk, l, hl, e⟩ | ⟨k, hk, l, hl, e⟩ | ⟨c, hc, e⟩ |
    ⟨c, hc, d, hd, e⟩ | ⟨k, hk, c, hc, e⟩
  · exact (cAll_ne_cEq e).elim
  · exact (cAll_ne_cMem e).elim
  · exact (cAll_ne_cNeg e).elim
  · exact (cAll_ne_cAnd e).elim
  · obtain ⟨rfl, rfl⟩ := cAll_inj.mp e
    exact ⟨hk, hc⟩

/-! ## Assignments: update and composition -/

/-- The assignment `s` with value `x` at `i`. -/
def upd (s i x : V) : V := graph (omega V) (fun n => ifSet (n = i) x (app s n))

/-- `j ∘ s` for an assignment `s`. -/
def comp (j s : V) : V := graph (omega V) (fun n => app j (app s n))

section
variable {Γ : Ctx V} {u v w : Γ.I → V}
theorem upd_df (hu : DT Γ u) (hv : DT Γ v) (hw : DT Γ w) :
    DT Γ (fun i => upd (u i) (v i) (w i)) := by
  unfold upd
  definable
theorem comp_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => comp (u i) (v i)) := by
  unfold comp
  definable
end

section
variable {M N s i j x n : V}

theorem defUpdFn (s i x : V) : T₁ (fun n => ifSet (n = i) x (app s n)) := by definable
theorem defCompFn (j s : V) : T₁ (fun n => app j (app s n)) := by definable

theorem app_upd (hn : n ∈ omega V) : app (upd s i x) n = ifSet (n = i) x (app s n) :=
  app_graph (defUpdFn s i x) hn

theorem app_upd_same (hi : i ∈ omega V) : app (upd s i x) i = x := by
  rw [app_upd hi, ifSet_pos rfl]

theorem app_upd_ne (hn : n ∈ omega V) (h : n ≠ i) : app (upd s i x) n = app s n := by
  rw [app_upd hn, ifSet_neg h]

theorem isFun_upd (hs : IsFun s (omega V) M) (hx : x ∈ M) : IsFun (upd s i x) (omega V) M := by
  apply isFun_graph (defUpdFn s i x)
  intro n hn
  by_cases h : n = i
  · rw [ifSet_pos h]; exact hx
  · rw [ifSet_neg h]; exact hs.app hn

theorem upd_mem_funcs (hs : s ∈ funcs (omega V) M) (hx : x ∈ M) :
    upd s i x ∈ funcs (omega V) M :=
  mem_funcs.mpr (isFun_upd (mem_funcs.mp hs) hx)

theorem app_comp (hn : n ∈ omega V) : app (comp j s) n = app j (app s n) :=
  app_graph (defCompFn j s) hn

theorem isFun_comp (hj : IsFun j M N) (hs : IsFun s (omega V) M) :
    IsFun (comp j s) (omega V) N :=
  isFun_graph (defCompFn j s) (fun _ hn => hj.app (hs.app hn))

theorem comp_mem_funcs (hj : IsFun j M N) (hs : s ∈ funcs (omega V) M) :
    comp j s ∈ funcs (omega V) N :=
  mem_funcs.mpr (isFun_comp hj (mem_funcs.mp hs))

/-- Composition commutes with updating (no hypotheses are needed). -/
theorem comp_upd' : comp j (upd s i x) = upd (comp j s) i (app j x) := by
  apply ext
  intro z
  unfold comp
  rw [mem_graph (defCompFn j (upd s i x))]
  show _ ↔ z ∈ graph (omega V) (fun n => ifSet (n = i) (app j x) (app (graph (omega V) (fun n => app j (app s n))) n))
  rw [mem_graph (defUpdFn _ i (app j x))]
  have e : ∀ n, n ∈ omega V → app j (app (upd s i x) n) =
      ifSet (n = i) (app j x) (app (graph (omega V) (fun n => app j (app s n))) n) := by
    intro n hn
    rw [app_upd hn, app_graph (defCompFn j s) hn]
    by_cases h : n = i
    · rw [ifSet_pos h, ifSet_pos h]
    · rw [ifSet_neg h, ifSet_neg h]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, by rw [e n hn]⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, by rw [e n hn]⟩

set_option linter.unusedVariables false in
theorem comp_upd (hj : IsFun j M M) (hs : s ∈ funcs (omega V) M) (hi : i ∈ omega V)
    (hx : x ∈ M) : comp j (upd s i x) = upd (comp j s) i (app j x) := comp_upd'

end

/-! ## The immediate-subformula relation is well-founded -/

/-- `subR a x`: `a` is an immediate subformula of `x`. -/
def subR (a x : V) : Prop :=
  x = cNeg a ∨ (∃ b, x = cAnd a b ∨ x = cAnd b a) ∨ (∃ i, x = cAll i a)

theorem subR_df {Γ : Ctx V} {u v : Γ.I → V} (hu : DT Γ u) (hv : DT Γ v) :
    DP Γ (fun i => subR (u i) (v i)) := by
  unfold subR
  definable

theorem defSubR : D₂ (subR (V := V)) := by definable

section
variable {i j a b y : V}
@[simp] theorem subR_cEq : ¬ subR y (cEq i j) := by simp [subR]
@[simp] theorem subR_cMem : ¬ subR y (cMem i j) := by simp [subR]
@[simp] theorem subR_cNeg : subR y (cNeg a) ↔ y = a := by
  simp [subR, eq_comm]
@[simp] theorem subR_cAnd : subR y (cAnd a b) ↔ y = a ∨ y = b := by
  simp only [subR, cAnd_ne_cNeg, cAnd_ne_cAll, cAnd_inj, false_or, or_false, exists_false]
  constructor
  · rintro ⟨c, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨b, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, .inr ⟨rfl, rfl⟩⟩
@[simp] theorem subR_cAll : subR y (cAll i a) ↔ y = a := by
  simp [subR, eq_comm]
end

theorem wf_subR : WFOn (Form V) (subR (V := V)) := by
  classical
  have acc : ∀ φ, φ ∈ Form V → ∀ s : V, φ ∈ s → ∃ x, x ∈ s ∧ ∀ y, y ∈ s → ¬ subR y x := by
    refine Form.induction (fun φ => ∀ s : V, φ ∈ s → ∃ x, x ∈ s ∧ ∀ y, y ∈ s → ¬ subR y x)
      (by definable) ?_ ?_ ?_ ?_ ?_
    · intro i j _ _ s hs
      exact ⟨_, hs, fun y _ => subR_cEq⟩
    · intro i j _ _ s hs
      exact ⟨_, hs, fun y _ => subR_cMem⟩
    · intro a _ ih s hs
      by_cases ha : a ∈ s
      · exact ih s ha
      · refine ⟨_, hs, fun y hy hr => ?_⟩
        rw [subR_cNeg] at hr
        exact ha (hr ▸ hy)
    · intro a b _ _ iha ihb s hs
      by_cases ha : a ∈ s
      · exact iha s ha
      by_cases hb : b ∈ s
      · exact ihb s hb
      refine ⟨_, hs, fun y hy hr => ?_⟩
      rw [subR_cAnd] at hr
      rcases hr with rfl | rfl
      · exact ha hy
      · exact hb hy
    · intro i a _ _ ih s hs
      by_cases ha : a ∈ s
      · exact ih s ha
      · refine ⟨_, hs, fun y hy hr => ?_⟩
        rw [subR_cAll] at hr
        exact ha (hr ▸ hy)
  intro s hs hn
  obtain ⟨φ, hφ⟩ := exists_mem hn
  exact acc φ (hs φ hφ) s hφ

/-! ## The satisfaction relation -/

/-- The recursion step: the assignments satisfying `x`, given the graph `g` of the
satisfaction function on the immediate subformulas of `x`. -/
def satStep (M x g : V) : V :=
  sep (funcs (omega V) M) (fun s =>
    (∃ i j, x = cEq i j ∧ app s i = app s j) ∨
    (∃ i j, x = cMem i j ∧ app s i ∈ app s j) ∨
    (∃ a, a ∈ Form V ∧ x = cNeg a ∧ s ∉ app g a) ∨
    (∃ a b, a ∈ Form V ∧ b ∈ Form V ∧ x = cAnd a b ∧ s ∈ app g a ∧ s ∈ app g b) ∨
    (∃ i a, a ∈ Form V ∧ x = cAll i a ∧ ∀ y, y ∈ M → upd s i y ∈ app g a))

theorem satStep_df {Γ : Ctx V} {m x g : Γ.I → V} (hm : DT Γ m) (hx : DT Γ x) (hg : DT Γ g) :
    DT Γ (fun i => satStep (m i) (x i) (g i)) := by
  unfold satStep
  definable

theorem defSatStep (M : V) : T₂ (satStep M) := by definable

theorem mem_satStep {M x g s : V} : s ∈ satStep M x g ↔ s ∈ funcs (omega V) M ∧
    ((∃ i j, x = cEq i j ∧ app s i = app s j) ∨
    (∃ i j, x = cMem i j ∧ app s i ∈ app s j) ∨
    (∃ a, a ∈ Form V ∧ x = cNeg a ∧ s ∉ app g a) ∨
    (∃ a b, a ∈ Form V ∧ b ∈ Form V ∧ x = cAnd a b ∧ s ∈ app g a ∧ s ∈ app g b) ∨
    (∃ i a, a ∈ Form V ∧ x = cAll i a ∧ ∀ y, y ∈ M → upd s i y ∈ app g a)) := by
  unfold satStep
  rw [mem_sep (by definable)]

theorem satStep_local (M : V) : PredLocal (Form V) (subR (V := V)) (satStep M) := by
  intro x _ u v e
  have key : ∀ a, a ∈ Form V → subR a x → app u a = app v a := by
    intro a ha hr
    unfold app
    exact congrArg desc (funext fun z => propext (e a ha hr z))
  apply ext
  intro s
  rw [mem_satStep, mem_satStep]
  refine and_congr_right fun _ => or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_)))
  · refine exists_congr fun a => and_congr_right fun ha => and_congr_right fun hx => ?_
    rw [key a ha (hx ▸ subR_cNeg.mpr rfl)]
  · refine exists_congr fun a => exists_congr fun b => and_congr_right fun ha =>
      and_congr_right fun hb => and_congr_right fun hx => ?_
    rw [key a ha (hx ▸ subR_cAnd.mpr (.inl rfl)), key b hb (hx ▸ subR_cAnd.mpr (.inr rfl))]
  · refine exists_congr fun i => exists_congr fun a => and_congr_right fun ha =>
      and_congr_right fun hx => ?_
    rw [key a ha (hx ▸ subR_cAll.mpr rfl)]

/-- The graph of the satisfaction function of `(M, ∈)` on `Form V`. -/
def satGraph (M : V) : V := recGraph (Form V) (subR (V := V)) (satStep M)

/-- The set of assignments `s ∈ funcs (omega V) M` satisfying `φ` in `(M, ∈)`. -/
def Sat (M φ : V) : V := sep (funcs (omega V) M) (fun s => s ∈ app (satGraph M) φ)

theorem satGraph_df {Γ : Ctx V} {m : Γ.I → V} (hm : DT Γ m) :
    DT Γ (fun i => satGraph (m i)) := by
  unfold satGraph
  definable

theorem Sat_df {Γ : Ctx V} {m f : Γ.I → V} (hm : DT Γ m) (hf : DT Γ f) :
    DT Γ (fun i => Sat (m i) (f i)) := by
  unfold Sat
  definable

theorem defSat (M : V) : T₁ (Sat M) := by definable

section
variable {M φ s i j a b : V}

theorem mem_Sat : s ∈ Sat M φ ↔ s ∈ funcs (omega V) M ∧ s ∈ app (satGraph M) φ := by
  unfold Sat
  rw [mem_sep (by definable)]

theorem Sat_sub : Sat M φ ⊆ funcs (omega V) M := fun _ h => (mem_Sat.mp h).1

theorem app_satGraph (hφ : φ ∈ Form V) : app (satGraph M) φ = satStep M φ (satGraph M) :=
  wf_subR.rec_eq defSubR (defSatStep M) (satStep_local M) hφ

theorem mem_app_satGraph (hs : s ∈ funcs (omega V) M) : s ∈ app (satGraph M) a ↔ s ∈ Sat M a :=
  ⟨fun h => mem_Sat.mpr ⟨hs, h⟩, fun h => (mem_Sat.mp h).2⟩

theorem Sat_eq_app (hφ : φ ∈ Form V) : Sat M φ = app (satGraph M) φ := by
  apply ext
  intro s
  rw [mem_Sat]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [app_satGraph hφ] at h
  exact (mem_satStep.mp h).1

theorem mem_Sat_step (hφ : φ ∈ Form V) : s ∈ Sat M φ ↔ s ∈ satStep M φ (satGraph M) := by
  rw [Sat_eq_app hφ, app_satGraph hφ]

theorem mem_Sat_eq (hi : i ∈ omega V) (hj : j ∈ omega V) (hs : s ∈ funcs (omega V) M) :
    s ∈ Sat M (cEq i j) ↔ app s i = app s j := by
  rw [mem_Sat_step (cEq_mem_Form hi hj), mem_satStep]
  simp only [cEq_inj, cEq_ne_cMem, cEq_ne_cNeg, cEq_ne_cAnd, cEq_ne_cAll, false_and, and_false,
    exists_false, or_false, hs, true_and]
  constructor
  · rintro ⟨k, l, ⟨rfl, rfl⟩, h⟩
    exact h
  · exact fun h => ⟨i, j, ⟨rfl, rfl⟩, h⟩

theorem mem_Sat_mem (hi : i ∈ omega V) (hj : j ∈ omega V) (hs : s ∈ funcs (omega V) M) :
    s ∈ Sat M (cMem i j) ↔ app s i ∈ app s j := by
  rw [mem_Sat_step (cMem_mem_Form hi hj), mem_satStep]
  simp only [cMem_inj, cMem_ne_cEq, cMem_ne_cNeg, cMem_ne_cAnd, cMem_ne_cAll, false_and, and_false,
    exists_false, or_false, false_or, hs, true_and]
  constructor
  · rintro ⟨k, l, ⟨rfl, rfl⟩, h⟩
    exact h
  · exact fun h => ⟨i, j, ⟨rfl, rfl⟩, h⟩

theorem mem_Sat_neg (ha : a ∈ Form V) (hs : s ∈ funcs (omega V) M) :
    s ∈ Sat M (cNeg a) ↔ s ∉ Sat M a := by
  rw [mem_Sat_step (cNeg_mem_Form ha), mem_satStep]
  simp only [cNeg_inj, cNeg_ne_cEq, cNeg_ne_cMem, cNeg_ne_cAnd, cNeg_ne_cAll, false_and, and_false,
    exists_false, or_false, false_or, hs, true_and]
  constructor
  · rintro ⟨c, _, rfl, h⟩
    exact fun k => h ((mem_app_satGraph hs).mpr k)
  · exact fun h => ⟨a, ha, rfl, fun k => h ((mem_app_satGraph hs).mp k)⟩

theorem mem_Sat_and (ha : a ∈ Form V) (hb : b ∈ Form V) (hs : s ∈ funcs (omega V) M) :
    s ∈ Sat M (cAnd a b) ↔ s ∈ Sat M a ∧ s ∈ Sat M b := by
  rw [mem_Sat_step (cAnd_mem_Form ha hb), mem_satStep]
  simp only [cAnd_inj, cAnd_ne_cEq, cAnd_ne_cMem, cAnd_ne_cNeg, cAnd_ne_cAll, false_and, and_false,
    exists_false, or_false, false_or, hs, true_and]
  constructor
  · rintro ⟨c, d, _, _, ⟨rfl, rfl⟩, h, k⟩
    exact ⟨(mem_app_satGraph hs).mp h, (mem_app_satGraph hs).mp k⟩
  · exact fun h => ⟨a, b, ha, hb, ⟨rfl, rfl⟩, (mem_app_satGraph hs).mpr h.1,
      (mem_app_satGraph hs).mpr h.2⟩

theorem mem_Sat_all (hi : i ∈ omega V) (ha : a ∈ Form V) (hs : s ∈ funcs (omega V) M) :
    s ∈ Sat M (cAll i a) ↔ ∀ x, x ∈ M → upd s i x ∈ Sat M a := by
  rw [mem_Sat_step (cAll_mem_Form hi ha), mem_satStep]
  simp only [cAll_inj, cAll_ne_cEq, cAll_ne_cMem, cAll_ne_cNeg, cAll_ne_cAnd, false_and, and_false,
    exists_false, false_or, hs, true_and]
  constructor
  · rintro ⟨k, c, _, ⟨rfl, rfl⟩, h⟩
    exact fun x hx => (mem_app_satGraph (upd_mem_funcs hs hx)).mp (h x hx)
  · exact fun h => ⟨i, a, ha, ⟨rfl, rfl⟩,
      fun x hx => (mem_app_satGraph (upd_mem_funcs hs hx)).mpr (h x hx)⟩

end

/-! ## Internal elementarity -/

/-- `j : M → M` preserves satisfaction of every internal formula. -/
def IElem (M j : V) : Prop :=
  IsFun j M M ∧ ∀ φ, φ ∈ Form V → ∀ s, s ∈ funcs (omega V) M →
    (s ∈ Sat M φ ↔ comp j s ∈ Sat M φ)

theorem IElem_df {Γ : Ctx V} {m j : Γ.I → V} (hm : DT Γ m) (hj : DT Γ j) :
    DP Γ (fun i => IElem (m i) (j i)) := by
  unfold IElem
  definable

theorem defIElem : D₂ (IElem (V := V)) := by definable

/-! ### External formulas are internal formulas -/

/-- Extend a naming of the free variables by the fresh index `k`. -/
def extName {α : Type} (ρ : α → Nat) (k : Nat) : Option α → Nat
  | none => k
  | some i => ρ i

/-- The code of an external formula: `ρ` names the free variables, `k` is a fresh index. -/
def code : {α : Type} → Formula α → (α → Nat) → Nat → V
  | _, .eq i j, ρ, _ => cEq (num (ρ i)) (num (ρ j))
  | _, .mem i j, ρ, _ => cMem (num (ρ i)) (num (ρ j))
  | _, .neg a, ρ, k => cNeg (code a ρ k)
  | _, .and a b, ρ, k => cAnd (code a ρ k) (code b ρ k)
  | _, .all a, ρ, k => cAll (num k) (code a (extName ρ k) (k+1))

theorem code_mem_Form {α : Type} (φ : Formula α) :
    ∀ (ρ : α → Nat) (k : Nat), (code φ ρ k : V) ∈ Form V := by
  induction φ with
  | eq i j => exact fun ρ k => cEq_mem_Form (num_mem_omega _) (num_mem_omega _)
  | mem i j => exact fun ρ k => cMem_mem_Form (num_mem_omega _) (num_mem_omega _)
  | neg a ih => exact fun ρ k => cNeg_mem_Form (ih ρ k)
  | and a b iha ihb => exact fun ρ k => cAnd_mem_Form (iha ρ k) (ihb ρ k)
  | all a ih => exact fun ρ k => cAll_mem_Form (num_mem_omega _) (ih _ _)

/-- The truth lemma: internal satisfaction of the code agrees with external satisfaction. -/
theorem sat_code {M : V} {α : Type} (φ : Formula α) :
    ∀ (ρ : α → Nat) (k : Nat) (s : V) (v : α → V), s ∈ funcs (omega V) M →
      (∀ i, ρ i < k) → (∀ i, app s (num (ρ i)) = v i) →
      (s ∈ Sat M (code φ ρ k) ↔ φ.sat M v) := by
  induction φ with
  | eq i j =>
    intro ρ k s v hs _ hv
    rw [code, mem_Sat_eq (num_mem_omega _) (num_mem_omega _) hs, hv, hv]
    exact Iff.rfl
  | mem i j =>
    intro ρ k s v hs _ hv
    rw [code, mem_Sat_mem (num_mem_omega _) (num_mem_omega _) hs, hv, hv]
    exact Iff.rfl
  | neg a ih =>
    intro ρ k s v hs hk hv
    rw [code, mem_Sat_neg (code_mem_Form a ρ k) hs]
    exact not_congr (ih ρ k s v hs hk hv)
  | and a b iha ihb =>
    intro ρ k s v hs hk hv
    rw [code, mem_Sat_and (code_mem_Form a ρ k) (code_mem_Form b ρ k) hs]
    exact and_congr (iha ρ k s v hs hk hv) (ihb ρ k s v hs hk hv)
  | all a ih =>
    intro ρ k s v hs hk hv
    rw [code, mem_Sat_all (num_mem_omega _) (code_mem_Form a _ _) hs]
    show _ ↔ ∀ x, x ∈ M → a.sat M (extendEnv v x)
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    apply ih (extName ρ k) (k+1) (upd s (num k) x) (extendEnv v x) (upd_mem_funcs hs hx)
    · intro i
      cases i with
      | none => exact Nat.lt_succ_self k
      | some i => exact Nat.lt_succ_of_lt (hk i)
    · intro i
      cases i with
      | none => exact app_upd_same (num_mem_omega k)
      | some i =>
        show app (upd s (num k) x) (num (ρ i)) = v i
        rw [app_upd_ne (num_mem_omega _) (num_ne (Nat.ne_of_lt (hk i)))]
        exact hv i

/-- Every finite external assignment into `M` is an initial part of an internal one. -/
theorem exists_assignment {M d : V} (hd : d ∈ M) {n : Nat} (v : Fin n → V)
    (hv : ∀ i, v i ∈ M) :
    ∀ m : Nat, ∃ s, s ∈ funcs (omega V) M ∧ ∀ i : Fin n, i.val < m → app s (num i.val) = v i := by
  intro m
  induction m with
  | zero =>
    exact ⟨graph (omega V) (fun _ => d),
      mem_funcs.mpr (isFun_graph (by definable) (fun _ _ => hd)),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨s, hs, h⟩ := ih
    by_cases hm : m < n
    · refine ⟨upd s (num m) (v ⟨m, hm⟩), upd_mem_funcs hs (hv _), ?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | e
      · rw [app_upd_ne (num_mem_omega _) (num_ne (Nat.ne_of_lt l))]
        exact h i l
      · have : i = ⟨m, hm⟩ := Fin.ext e
        subst this
        exact app_upd_same (num_mem_omega m)
    · refine ⟨s, hs, fun i hi => h i ?_⟩
      exact Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hm)

/-- Internal elementarity implies the external notion. -/
theorem IElem.elementary {M j : V} (h : IElem M j) : Elementary M j := by
  classical
  by_cases hM : ∃ d, d ∈ M
  · obtain ⟨d, hd⟩ := hM
    apply (Audit.finite_iff_elementary hd).mp
    refine ⟨h.1, ?_⟩
    intro n φ v hv
    obtain ⟨s, hs, hsv⟩ := exists_assignment hd v hv n
    have c : (code φ (fun i : Fin n => i.val) n : V) ∈ Form V := code_mem_Form φ _ _
    have e1 := sat_code (M := M) φ (fun i : Fin n => i.val) n s v hs (fun i => i.isLt)
      (fun i => hsv i i.isLt)
    have e2 := sat_code (M := M) φ (fun i : Fin n => i.val) n (comp j s)
      (fun i => app j (v i)) (comp_mem_funcs h.1 hs) (fun i => i.isLt)
      (fun i => by rw [app_comp (num_mem_omega _), hsv i i.isLt])
    exact e1.symm.trans ((h.2 _ c s hs).trans e2)
  · refine ⟨h.1, ?_⟩
    intro ι φ v hv
    have e : v = fun i => app j (v i) := funext fun i => (hM ⟨_, hv i⟩).elim
    rw [← e]

/-! ## Local characterisation of the satisfaction function -/

/-- `g` is a function on `Form V` into `pow (funcs (omega V) M)` satisfying the five
Tarski clauses.  All quantifiers are bounded by `Form V`, `omega V`, `funcs (omega V) M`
and `M`. -/
def SatClause (M g : V) : Prop :=
  IsFun g (Form V) (pow (funcs (omega V) M)) ∧
  (∀ i, i ∈ omega V → ∀ j, j ∈ omega V → ∀ s, s ∈ funcs (omega V) M →
    (s ∈ app g (cEq i j) ↔ app s i = app s j)) ∧
  (∀ i, i ∈ omega V → ∀ j, j ∈ omega V → ∀ s, s ∈ funcs (omega V) M →
    (s ∈ app g (cMem i j) ↔ app s i ∈ app s j)) ∧
  (∀ a, a ∈ Form V → ∀ s, s ∈ funcs (omega V) M →
    (s ∈ app g (cNeg a) ↔ s ∉ app g a)) ∧
  (∀ a, a ∈ Form V → ∀ b, b ∈ Form V → ∀ s, s ∈ funcs (omega V) M →
    (s ∈ app g (cAnd a b) ↔ s ∈ app g a ∧ s ∈ app g b)) ∧
  (∀ i, i ∈ omega V → ∀ a, a ∈ Form V → ∀ s, s ∈ funcs (omega V) M →
    (s ∈ app g (cAll i a) ↔ ∀ x, x ∈ M → upd s i x ∈ app g a))

theorem SatClause_df {Γ : Ctx V} {m g : Γ.I → V} (hm : DT Γ m) (hg : DT Γ g) :
    DP Γ (fun i => SatClause (m i) (g i)) := by
  unfold SatClause
  definable

theorem defSatClause : D₂ (SatClause (V := V)) := by definable

theorem app_graph_Sat {M φ : V} (hφ : φ ∈ Form V) :
    app (graph (Form V) (Sat M)) φ = Sat M φ :=
  app_graph (defSat M) hφ

theorem isFun_graph_Sat (M : V) :
    IsFun (graph (Form V) (Sat M)) (Form V) (pow (funcs (omega V) M)) :=
  isFun_graph (defSat M) (fun _ _ => mem_pow.mpr Sat_sub)

theorem Sat_graph_clause (M : V) : SatClause M (graph (Form V) (Sat M)) := by
  refine ⟨isFun_graph_Sat M, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj s hs
    rw [app_graph_Sat (cEq_mem_Form hi hj)]
    exact mem_Sat_eq hi hj hs
  · intro i hi j hj s hs
    rw [app_graph_Sat (cMem_mem_Form hi hj)]
    exact mem_Sat_mem hi hj hs
  · intro a ha s hs
    rw [app_graph_Sat (cNeg_mem_Form ha), app_graph_Sat ha]
    exact mem_Sat_neg ha hs
  · intro a ha b hb s hs
    rw [app_graph_Sat (cAnd_mem_Form ha hb), app_graph_Sat ha, app_graph_Sat hb]
    exact mem_Sat_and ha hb hs
  · intro i hi a ha s hs
    rw [app_graph_Sat (cAll_mem_Form hi ha), app_graph_Sat ha]
    exact mem_Sat_all hi ha hs

/-- The values of a function satisfying the Tarski clauses are the satisfaction sets. -/
theorem SatClause.app_eq {M g : V} (h : SatClause M g) :
    ∀ φ, φ ∈ Form V → app g φ = Sat M φ := by
  obtain ⟨hf, hEq, hMem, hNeg, hAnd, hAll⟩ := h
  have sub : ∀ φ, φ ∈ Form V → app g φ ⊆ funcs (omega V) M :=
    fun φ hφ => mem_pow.mp (hf.app hφ)
  have ext' : ∀ φ, φ ∈ Form V →
      (∀ s, s ∈ funcs (omega V) M → (s ∈ app g φ ↔ s ∈ Sat M φ)) → app g φ = Sat M φ := by
    intro φ hφ e
    apply ext
    intro s
    exact ⟨fun k => (e s (sub φ hφ s k)).mp k, fun k => (e s (Sat_sub s k)).mpr k⟩
  refine Form.induction (fun φ => app g φ = Sat M φ) (by definable) ?_ ?_ ?_ ?_ ?_
  · intro i j hi hj
    refine ext' _ (cEq_mem_Form hi hj) fun s hs => ?_
    rw [hEq i hi j hj s hs, mem_Sat_eq hi hj hs]
  · intro i j hi hj
    refine ext' _ (cMem_mem_Form hi hj) fun s hs => ?_
    rw [hMem i hi j hj s hs, mem_Sat_mem hi hj hs]
  · intro a ha ih
    refine ext' _ (cNeg_mem_Form ha) fun s hs => ?_
    rw [hNeg a ha s hs, mem_Sat_neg ha hs, ih]
  · intro a b ha hb iha ihb
    refine ext' _ (cAnd_mem_Form ha hb) fun s hs => ?_
    rw [hAnd a ha b hb s hs, mem_Sat_and ha hb hs, iha, ihb]
  · intro i a hi ha ih
    refine ext' _ (cAll_mem_Form hi ha) fun s hs => ?_
    rw [hAll i hi a ha s hs, mem_Sat_all hi ha hs, ih]

theorem SatClause.eq {M g : V} (h : SatClause M g) : g = graph (Form V) (Sat M) := by
  refine h.1.ext (isFun_graph_Sat M) fun φ hφ => ?_
  rw [h.app_eq φ hφ, app_graph_Sat hφ]

theorem satClause_iff {M g : V} : SatClause M g ↔ g = graph (Form V) (Sat M) :=
  ⟨SatClause.eq, fun e => e ▸ Sat_graph_clause M⟩

/-- A function on `Form V` with values included in `funcs (omega V) M` which satisfies the
Tarski clauses (the codomain `b` is irrelevant). -/
theorem SatClause.intro {M g b : V} (hf : IsFun g (Form V) b)
    (hsub : ∀ φ, φ ∈ Form V → app g φ ⊆ funcs (omega V) M)
    (hEq : ∀ i, i ∈ omega V → ∀ j, j ∈ omega V → ∀ s, s ∈ funcs (omega V) M →
      (s ∈ app g (cEq i j) ↔ app s i = app s j))
    (hMem : ∀ i, i ∈ omega V → ∀ j, j ∈ omega V → ∀ s, s ∈ funcs (omega V) M →
      (s ∈ app g (cMem i j) ↔ app s i ∈ app s j))
    (hNeg : ∀ a, a ∈ Form V → ∀ s, s ∈ funcs (omega V) M →
      (s ∈ app g (cNeg a) ↔ s ∉ app g a))
    (hAnd : ∀ a, a ∈ Form V → ∀ b, b ∈ Form V → ∀ s, s ∈ funcs (omega V) M →
      (s ∈ app g (cAnd a b) ↔ s ∈ app g a ∧ s ∈ app g b))
    (hAll : ∀ i, i ∈ omega V → ∀ a, a ∈ Form V → ∀ s, s ∈ funcs (omega V) M →
      (s ∈ app g (cAll i a) ↔ ∀ x, x ∈ M → upd s i x ∈ app g a)) : SatClause M g :=
  ⟨⟨hf.1, fun φ hφ => mem_pow.mpr (hsub φ hφ)⟩, hEq, hMem, hNeg, hAnd, hAll⟩

/-- Internal elementarity through any (equivalently: some) function satisfying the Tarski
clauses. -/
theorem IElem_iff_exists {M j : V} : IElem M j ↔ IsFun j M M ∧ ∃ g, SatClause M g ∧
    ∀ φ, φ ∈ Form V → ∀ s, s ∈ funcs (omega V) M → (s ∈ app g φ ↔ comp j s ∈ app g φ) := by
  constructor
  · intro h
    refine ⟨h.1, graph (Form V) (Sat M), Sat_graph_clause M, fun φ hφ s hs => ?_⟩
    rw [app_graph_Sat hφ]
    exact h.2 φ hφ s hs
  · rintro ⟨hf, g, hg, h⟩
    refine ⟨hf, fun φ hφ s hs => ?_⟩
    rw [← hg.app_eq φ hφ]
    exact h φ hφ s hs

theorem IElem_iff_forall {M j : V} : IElem M j ↔ IsFun j M M ∧ ∀ g, SatClause M g →
    ∀ φ, φ ∈ Form V → ∀ s, s ∈ funcs (omega V) M → (s ∈ app g φ ↔ comp j s ∈ app g φ) := by
  constructor
  · intro h
    refine ⟨h.1, fun g hg φ hφ s hs => ?_⟩
    rw [hg.app_eq φ hφ]
    exact h.2 φ hφ s hs
  · rintro ⟨hf, h⟩
    exact IElem_iff_exists.mpr ⟨hf, _, Sat_graph_clause M, h _ (Sat_graph_clause M)⟩

/-! ## Further facts about `Form V` (for absoluteness arguments) -/

/-- Closure under the formation rules, with quantifiers bounded by `omega V` and `F`. -/
def FormClosed (F : V) : Prop :=
  (∀ i, i ∈ omega V → ∀ j, j ∈ omega V → cEq i j ∈ F) ∧
  (∀ i, i ∈ omega V → ∀ j, j ∈ omega V → cMem i j ∈ F) ∧
  (∀ a, a ∈ F → cNeg a ∈ F) ∧
  (∀ a, a ∈ F → ∀ b, b ∈ F → cAnd a b ∈ F) ∧
  (∀ i, i ∈ omega V → ∀ a, a ∈ F → cAll i a ∈ F)

theorem FormClosed_df {Γ : Ctx V} {u : Γ.I → V} (hu : DT Γ u) :
    DP Γ (fun i => FormClosed (u i)) := by
  unfold FormClosed
  definable

theorem formClosed_Form : FormClosed (Form V) :=
  ⟨fun _ hi _ hj => cEq_mem_Form hi hj, fun _ hi _ hj => cMem_mem_Form hi hj,
    fun _ ha => cNeg_mem_Form ha, fun _ ha _ hb => cAnd_mem_Form ha hb,
    fun _ hi _ ha => cAll_mem_Form hi ha⟩

/-- `Form V` is included in every set closed under the formation rules. -/
theorem Form_subset_of_closed {F : V} (h : FormClosed F) : Form V ⊆ F := by
  obtain ⟨hEq, hMem, hNeg, hAnd, hAll⟩ := h
  exact Form.induction (fun φ => φ ∈ F) (by definable)
    (fun i j hi hj => hEq i hi j hj) (fun i j hi hj => hMem i hi j hj)
    (fun a _ ha => hNeg a ha) (fun a b _ _ ha hb => hAnd a ha b hb)
    (fun i a hi _ ha => hAll i hi a ha)

theorem Form_eq_iff {F : V} : F = Form V ↔ FormClosed F ∧ ∀ G, FormClosed G → F ⊆ G := by
  constructor
  · rintro rfl
    exact ⟨formClosed_Form, fun G hG => Form_subset_of_closed hG⟩
  · rintro ⟨hc, hl⟩
    exact ext fun z => ⟨hl _ formClosed_Form z, Form_subset_of_closed hc z⟩

/-- A map which fixes the natural numbers and commutes with pairing (on a transitive set
containing all formulas) fixes every formula. -/
theorem Form.fixed {M j : V} (hM : TransSet M) (hF : Form V ⊆ M)
    (hω : ∀ n, n ∈ omega V → app j n = n)
    (hop : ∀ x y, op x y ∈ M → app j x = x → app j y = y → app j (op x y) = op x y) :
    ∀ φ, φ ∈ Form V → app j φ = φ := by
  have inner : ∀ t x : V, op t x ∈ M → x ∈ M :=
    fun t x h => hM _ (hM _ h _ (mem_up.mpr (.inr rfl))) _ (mem_up.mpr (.inr rfl))
  refine Form.induction (fun φ => app j φ = φ) (by definable) ?_ ?_ ?_ ?_ ?_
  · intro i k hi hk
    have h : op ∅ (op i k) ∈ M := hF _ (cEq_mem_Form hi hk)
    exact hop _ _ h (hω _ empty_mem_omega) (hop _ _ (inner _ _ h) (hω i hi) (hω k hk))
  · intro i k hi hk
    have h : op (num 1) (op i k) ∈ M := hF _ (cMem_mem_Form hi hk)
    exact hop _ _ h (hω _ (num_mem_omega 1)) (hop _ _ (inner _ _ h) (hω i hi) (hω k hk))
  · intro a ha ih
    have h : op (num 2) a ∈ M := hF _ (cNeg_mem_Form ha)
    exact hop _ _ h (hω _ (num_mem_omega 2)) ih
  · intro a b ha hb iha ihb
    have h : op (num 3) (op a b) ∈ M := hF _ (cAnd_mem_Form ha hb)
    exact hop _ _ h (hω _ (num_mem_omega 3)) (hop _ _ (inner _ _ h) iha ihb)
  · intro i a hi ha ih
    have h : op (num 4) (op i a) ∈ M := hF _ (cAll_mem_Form hi ha)
    exact hop _ _ h (hω _ (num_mem_omega 4)) (hop _ _ (inner _ _ h) (hω i hi) ih)

theorem desc_of_not_exists {p : V → Prop} (h : ¬ ∃ x, p x) : desc p = ∅ := by
  rw [desc, dif_neg]
  rintro ⟨x, hx⟩
  exact h ⟨x, (hx x).mpr rfl⟩

/-- Outside `Form V` the satisfaction set is empty. -/
theorem Sat_of_not_mem_Form {M φ : V} (hφ : φ ∉ Form V) : Sat M φ = ∅ := by
  apply ext
  intro s
  refine ⟨fun h => ?_, fun h => (not_mem_empty s h).elim⟩
  have e : app (satGraph M) φ = ∅ := by
    unfold app
    apply desc_of_not_exists
    rintro ⟨y, hy⟩
    have d : T₁ (recVal (Form V) (subR (V := V)) (satStep M)) :=
      defRecVal _ defSubR (defSatStep M)
    exact hφ ((op_mem_graph d).mp hy).1
  rw [mem_Sat, e] at h
  exact h.2

end
end Bk
