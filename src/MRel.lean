import Compilation
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Intro
import Lean.Meta.Tactic.Assumption
import Lean.Meta.Tactic.Unfold

/-!
# Relativised definability and transfer along elementary maps

`RT M Γ f` / `RP M Γ p` mirror the calculus `DT` / `DP`, but every quantifier
is bounded by the set `M`, there are no parameters, and all side conditions
are only required on assignments whose variables lie in `M`
(`Γ.inside M i`). Such predicates compile to formulas evaluated by
`Formula.sat M`, hence they are preserved by every `Elementary M j`.
The tactic `rdefinable` is the analogue of `definable`; the closure rule of an
operation `c` is named `c_rdf`.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## The calculus -/

/-- Every variable of the context takes a value in `M` at the assignment `i`. -/
def Ctx.inside (Γ : Ctx V) (M : V) (i : Γ.I) : Prop := ∀ x, Γ.var x → x i ∈ M

mutual
inductive RT (M : V) : (Γ : Ctx V) → (Γ.I → V) → Prop
  | var {Γ : Ctx V} {x} : Γ.var x → RT M Γ x
  | unique {Γ : Ctx V} {f : Γ.I → V} {p : Γ.I → V → Prop} :
      RP M Γ.more (fun i => p i.1 i.2) →
      (∀ i, Γ.inside M i → f i ∈ M ∧ ∀ y, y ∈ M → (p i y ↔ y = f i)) → RT M Γ f

inductive RP (M : V) : (Γ : Ctx V) → (Γ.I → Prop) → Prop
  | mem {Γ : Ctx V} {x y} : RT M Γ x → RT M Γ y → RP M Γ (fun i => x i ∈ y i)
  | eq {Γ : Ctx V} {x y} : RT M Γ x → RT M Γ y → RP M Γ (fun i => x i = y i)
  | neg {Γ : Ctx V} {p} : RP M Γ p → RP M Γ (fun i => ¬ p i)
  | and {Γ : Ctx V} {p q} : RP M Γ p → RP M Γ q → RP M Γ (fun i => p i ∧ q i)
  | or {Γ : Ctx V} {p q} : RP M Γ p → RP M Γ q → RP M Γ (fun i => p i ∨ q i)
  | imp {Γ : Ctx V} {p q} : RP M Γ p → RP M Γ q → RP M Γ (fun i => p i → q i)
  | iff {Γ : Ctx V} {p q} : RP M Γ p → RP M Γ q → RP M Γ (fun i => p i ↔ q i)
  | all {Γ : Ctx V} {p : Γ.I → V → Prop} :
      RP M Γ.more (fun i => p i.1 i.2) → RP M Γ (fun i => ∀ x, x ∈ M → p i x)
  | ex {Γ : Ctx V} {p : Γ.I → V → Prop} :
      RP M Γ.more (fun i => p i.1 i.2) → RP M Γ (fun i => ∃ x, x ∈ M ∧ p i x)
  | congr {Γ : Ctx V} {p q : Γ.I → Prop} :
      RP M Γ p → (∀ i, Γ.inside M i → (p i ↔ q i)) → RP M Γ q
end

theorem Ctx.inside_more {M : V} {Γ : Ctx V} {i : Γ.more.I} :
    Γ.more.inside M i ↔ Γ.inside M i.1 ∧ i.2 ∈ M := by
  constructor
  · intro h
    exact ⟨fun x hx => h (fun k => x k.1) (.inr ⟨x,hx,rfl⟩), h Prod.snd (.inl rfl)⟩
  · rintro ⟨h,k⟩ _ (rfl|⟨x,hx,rfl⟩)
    · exact k
    · exact h x hx

theorem Ctx.inside_nil {M : V} (i : (Ctx.nil V).I) : (Ctx.nil V).inside M i :=
  fun _ h => h.elim

theorem Weaken.inside {Γ Δ : Ctx V} {f : Δ.I → Γ.I} (h : Weaken Γ Δ f) {M : V} {i : Δ.I}
    (hi : Δ.inside M i) : Γ.inside M (f i) :=
  fun x hx => hi _ (h x hx)

theorem RT.mem_of_inside {M : V} {Γ : Ctx V} {f : Γ.I → V} (h : RT M Γ f) {i : Γ.I}
    (hi : Γ.inside M i) : f i ∈ M :=
  match h with
  | .var hx => hi _ hx
  | .unique _ e => (e i hi).1

mutual
theorem RT.move {M : V} {Γ : Ctx V} {x : Γ.I → V} (hx : RT M Γ x) {Δ : Ctx V} {f : Δ.I → Γ.I}
    (hf : Weaken Γ Δ f) : RT M Δ (fun i => x (f i)) :=
  match hx with
  | .var h => .var (hf _ h)
  | .unique h e => .unique (h.move hf.more) (fun i hi => e (f i) (hf.inside hi))

theorem RP.move {M : V} {Γ : Ctx V} {p : Γ.I → Prop} (hp : RP M Γ p) {Δ : Ctx V} {f : Δ.I → Γ.I}
    (hf : Weaken Γ Δ f) : RP M Δ (fun i => p (f i)) :=
  match hp with
  | .mem a b => .mem (a.move hf) (b.move hf)
  | .eq a b => .eq (a.move hf) (b.move hf)
  | .neg a => .neg (a.move hf)
  | .and a b => .and (a.move hf) (b.move hf)
  | .or a b => .or (a.move hf) (b.move hf)
  | .imp a b => .imp (a.move hf) (b.move hf)
  | .iff a b => .iff (a.move hf) (b.move hf)
  | .ex a => .ex (a.move hf.more)
  | .all a => .all (a.move hf.more)
  | .congr a e => .congr (a.move hf) (fun i hi => e (f i) (hf.inside hi))
end

theorem RT.last {M : V} {Γ : Ctx V} : RT M Γ.more (fun i => i.2) := .var (.inl rfl)

theorem RT.old {M : V} {Γ : Ctx V} {x : Γ.I → V} (h : RT M Γ x) :
    RT M Γ.more (fun i => x i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x,hx,rfl⟩

theorem RP.old {M : V} {Γ : Ctx V} {p : Γ.I → Prop} (h : RP M Γ p) :
    RP M Γ.more (fun i => p i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x,hx,rfl⟩

theorem RT.skip {M : V} {Γ : Ctx V} {p : Γ.more.I → V} (h : RT M Γ.more p) :
    RT M Γ.more.more (fun i => p (i.1.1, i.2)) := by
  apply h.move (f := fun i : Γ.more.more.I => (i.1.1, i.2))
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,Or.inr ⟨_,hx,rfl⟩,rfl⟩

theorem RP.skip {M : V} {Γ : Ctx V} {p : Γ.more.I → Prop} (h : RP M Γ.more p) :
    RP M Γ.more.more (fun i => p (i.1.1, i.2)) := by
  apply h.move (f := fun i : Γ.more.more.I => (i.1.1, i.2))
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,Or.inr ⟨_,hx,rfl⟩,rfl⟩

variable {M : V} {Γ : Ctx V}

/-- A term may be replaced by one agreeing with it on all assignments inside `M`. -/
theorem RT.congr {f g : Γ.I → V} (h : RT M Γ f) (e : ∀ i, Γ.inside M i → f i = g i) :
    RT M Γ g := by
  refine RT.unique (p := fun i y => y = f i) (.eq .last h.old) ?_
  intro i hi
  rw [← e i hi]
  exact ⟨h.mem_of_inside hi, fun _ _ => Iff.rfl⟩

/-- Apply a definable family of unary operations to a definable term. -/
theorem RT.instantiate {f : Γ.I → V → V} {x : Γ.I → V}
    (df : RT M Γ.more (fun i => f i.1 i.2)) (dx : RT M Γ x) :
    RT M Γ (fun i => f i (x i)) := by
  refine RT.unique (p := fun i y => ∃ z, z ∈ M ∧ (z = x i ∧ y = f i z)) ?_ ?_
  · apply RP.ex
    exact .and (.eq .last dx.old.old) (.eq RT.last.old df.skip)
  · intro i hi
    have hx : x i ∈ M := dx.mem_of_inside hi
    refine ⟨df.mem_of_inside (i := (i, x i)) (Ctx.inside_more.mpr ⟨hi,hx⟩), ?_⟩
    intro y _
    exact ⟨by rintro ⟨z, _, rfl, h⟩; exact h, fun h => ⟨x i,hx,rfl,h⟩⟩

/-- Substitute a definable term for the last variable of a predicate. -/
theorem RP.instantiate {p : Γ.I → V → Prop} {x : Γ.I → V}
    (dp : RP M Γ.more (fun i => p i.1 i.2)) (dx : RT M Γ x) :
    RP M Γ (fun i => p i (x i)) := by
  refine (RP.ex (p := fun i z => z = x i ∧ p i z) (.and (.eq .last dx.old) dp)).congr ?_
  intro i hi
  exact ⟨by rintro ⟨z, _, rfl, h⟩; exact h, fun h => ⟨x i,dx.mem_of_inside hi,rfl,h⟩⟩

/-! Substitution of relativised terms for the variables (generalises weakening and
`instantiate`). -/

/-- Every variable of `Γ` becomes a relativised term of `Δ` along `σ`. -/
def RSubst (M : V) (Γ Δ : Ctx V) (σ : Δ.I → Γ.I) : Prop :=
  ∀ x, Γ.var x → RT M Δ (fun i => x (σ i))

theorem RSubst.more {Δ : Ctx V} {σ : Δ.I → Γ.I} (h : RSubst M Γ Δ σ) :
    RSubst M Γ.more Δ.more (fun i => (σ i.1, i.2)) := by
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact RT.last
  · exact (h x hx).old

theorem RSubst.inside {Δ : Ctx V} {σ : Δ.I → Γ.I} (h : RSubst M Γ Δ σ) {i : Δ.I}
    (hi : Δ.inside M i) : Γ.inside M (σ i) :=
  fun x hx => (h x hx).mem_of_inside hi

theorem RSubst.nil {Δ : Ctx V} : RSubst M (Ctx.nil V) Δ (fun _ => ()) :=
  fun _ h => h.elim

theorem RSubst.id : RSubst M Γ Γ (fun i => i) := fun _ h => .var h

theorem RSubst.cons {Δ : Ctx V} {σ : Δ.I → Γ.I} (h : RSubst M Γ Δ σ) {t : Δ.I → V}
    (ht : RT M Δ t) : RSubst M Γ.more Δ (fun i => (σ i, t i)) := by
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact ht
  · exact h x hx

mutual
theorem RT.subst {M : V} {Γ : Ctx V} {x : Γ.I → V} (hx : RT M Γ x) {Δ : Ctx V} {σ : Δ.I → Γ.I}
    (hσ : RSubst M Γ Δ σ) : RT M Δ (fun i => x (σ i)) :=
  match hx with
  | .var h => hσ _ h
  | .unique h e => .unique (h.subst hσ.more) (fun i hi => e (σ i) (hσ.inside hi))

theorem RP.subst {M : V} {Γ : Ctx V} {p : Γ.I → Prop} (hp : RP M Γ p) {Δ : Ctx V} {σ : Δ.I → Γ.I}
    (hσ : RSubst M Γ Δ σ) : RP M Δ (fun i => p (σ i)) :=
  match hp with
  | .mem a b => .mem (a.subst hσ) (b.subst hσ)
  | .eq a b => .eq (a.subst hσ) (b.subst hσ)
  | .neg a => .neg (a.subst hσ)
  | .and a b => .and (a.subst hσ) (b.subst hσ)
  | .or a b => .or (a.subst hσ) (b.subst hσ)
  | .imp a b => .imp (a.subst hσ) (b.subst hσ)
  | .iff a b => .iff (a.subst hσ) (b.subst hσ)
  | .ex a => .ex (a.subst hσ.more)
  | .all a => .all (a.subst hσ.more)
  | .congr a e => .congr (a.subst hσ) (fun i hi => e (σ i) (hσ.inside hi))
end

/-- A statement that does not mention the variables at all. -/
theorem RP.const {M : V} {Γ : Ctx V} (c : Prop) : RP M Γ (fun _ => c) := by
  have t : RP M Γ (fun _ => ∀ x, x ∈ M → x = x) :=
    RP.all (p := fun _ x => x = x) (.eq .last .last)
  by_cases h : c
  · exact t.congr fun _ _ => ⟨fun _ => h, fun _ _ _ => rfl⟩
  · exact t.neg.congr fun _ _ => ⟨fun n => (n fun _ _ => rfl).elim, fun hc => (h hc).elim⟩

/-- Membership in the ground set is trivial on the relevant assignments. -/
theorem RT.memM {x : Γ.I → V} (hx : RT M Γ x) : RP M Γ (fun i => x i ∈ M) :=
  (RP.eq hx hx).congr fun _ hi => ⟨fun _ => hx.mem_of_inside hi, fun _ => rfl⟩

theorem RT.ne {x y : Γ.I → V} (hx : RT M Γ x) (hy : RT M Γ y) : RP M Γ (fun i => x i ≠ y i) :=
  .neg (.eq hx hy)

theorem RT.notMem {x y : Γ.I → V} (hx : RT M Γ x) (hy : RT M Γ y) :
    RP M Γ (fun i => x i ∉ y i) :=
  .neg (.mem hx hy)

/-- Quantifiers bounded by a term coincide with their relativisations to a transitive `M`. -/
theorem RP.ball (hM : TransSet M) {u : Γ.I → V} {p : Γ.I → V → Prop} (hu : RT M Γ u)
    (hp : RP M Γ.more (fun i => p i.1 i.2)) : RP M Γ (fun i => ∀ z, z ∈ u i → p i z) := by
  refine (RP.all (p := fun i z => z ∈ u i → p i z) (.imp (.mem .last hu.old) hp)).congr ?_
  intro i hi
  exact ⟨fun h z hz => h z (hM _ (hu.mem_of_inside hi) z hz) hz, fun h z _ hz => h z hz⟩

theorem RP.bex (hM : TransSet M) {u : Γ.I → V} {p : Γ.I → V → Prop} (hu : RT M Γ u)
    (hp : RP M Γ.more (fun i => p i.1 i.2)) : RP M Γ (fun i => ∃ z, z ∈ u i ∧ p i z) := by
  refine (RP.ex (p := fun i z => z ∈ u i ∧ p i z) (.and (.mem .last hu.old) hp)).congr ?_
  intro i hi
  exact ⟨fun ⟨z,_,h⟩ => ⟨z,h⟩, fun ⟨z,hz,h⟩ => ⟨z,hM _ (hu.mem_of_inside hi) z hz,hz,h⟩⟩

/-- Nonemptiness of a term. -/
theorem RT.exMem (hM : TransSet M) {u : Γ.I → V} (hu : RT M Γ u) :
    RP M Γ (fun i => ∃ z, z ∈ u i) :=
  (RP.bex hM (p := fun _ _ => True) hu (RP.const True)).congr
    fun _ _ => ⟨fun ⟨z,hz,_⟩ => ⟨z,hz⟩, fun ⟨z,hz⟩ => ⟨z,hz,trivial⟩⟩

theorem RT.sub (hM : TransSet M) {x y : Γ.I → V} (hx : RT M Γ x) (hy : RT M Γ y) :
    RP M Γ (fun i => x i ⊆ y i) :=
  RP.ball hM (p := fun i z => z ∈ y i) hx (.mem .last hy.old)

/-! ## Arities

Elaboration hint. `RD₁ M p` unfolds to a function with implicit binders, so Lean inserts
implicit lambdas / arguments when a term of such a type is elaborated against an expected
type, and it then often cannot recover `p` when `p` is a `fun`. Robust ways of using lemmas
about these types: give the predicate explicitly (`e.transfer₁ (p := fun x => …)
(by rdefinable) hx`, `RD₁.congr (p := …) (by rdefinable) …`), use `apply` (`apply d.congr`,
`apply RD₂.of_nil`), write `@d` for an argument `d : RD₁ M p`, or use the dot-notation
variants `d.transfer e hx`. -/

def RD₁ (M : V) (p : V → Prop) :=
  ∀ {Γ : Ctx V} {x}, RT M Γ x → RP M Γ (fun i => p (x i))
def RD₂ (M : V) (p : V → V → Prop) :=
  ∀ {Γ : Ctx V} {x y}, RT M Γ x → RT M Γ y → RP M Γ (fun i => p (x i) (y i))
def RD₃ (M : V) (p : V → V → V → Prop) :=
  ∀ {Γ : Ctx V} {x y z}, RT M Γ x → RT M Γ y → RT M Γ z → RP M Γ (fun i => p (x i) (y i) (z i))
def RD₄ (M : V) (p : V → V → V → V → Prop) :=
  ∀ {Γ : Ctx V} {x y z w}, RT M Γ x → RT M Γ y → RT M Γ z → RT M Γ w →
    RP M Γ (fun i => p (x i) (y i) (z i) (w i))
def RD₅ (M : V) (p : V → V → V → V → V → Prop) :=
  ∀ {Γ : Ctx V} {x y z w u}, RT M Γ x → RT M Γ y → RT M Γ z → RT M Γ w → RT M Γ u →
    RP M Γ (fun i => p (x i) (y i) (z i) (w i) (u i))
def RT₁ (M : V) (f : V → V) :=
  ∀ {Γ : Ctx V} {x}, RT M Γ x → RT M Γ (fun i => f (x i))
def RT₂ (M : V) (f : V → V → V) :=
  ∀ {Γ : Ctx V} {x y}, RT M Γ x → RT M Γ y → RT M Γ (fun i => f (x i) (y i))
def RT₃ (M : V) (f : V → V → V → V) :=
  ∀ {Γ : Ctx V} {x y z}, RT M Γ x → RT M Γ y → RT M Γ z → RT M Γ (fun i => f (x i) (y i) (z i))

/-- A predicate that is relativised-definable in the standard context of one variable. -/
theorem RD₁.of_nil {p : V → Prop} (h : RP M (Ctx.nil V).more (fun i => p i.2)) : RD₁ M p := by
  intro Γ x hx
  exact h.subst (RSubst.nil.cons hx)

theorem RD₂.of_nil {p : V → V → Prop} (h : RP M (Ctx.nil V).more.more (fun i => p i.1.2 i.2)) :
    RD₂ M p := by
  intro Γ x y hx hy
  exact h.subst ((RSubst.nil.cons hx).cons hy)

theorem RD₃.of_nil {p : V → V → V → Prop}
    (h : RP M (Ctx.nil V).more.more.more (fun i => p i.1.1.2 i.1.2 i.2)) : RD₃ M p := by
  intro Γ x y z hx hy hz
  exact h.subst (((RSubst.nil.cons hx).cons hy).cons hz)

theorem RT₁.of_nil {f : V → V} (h : RT M (Ctx.nil V).more (fun i => f i.2)) : RT₁ M f := by
  intro Γ x hx
  exact h.subst (RSubst.nil.cons hx)

theorem RT₂.of_nil {f : V → V → V} (h : RT M (Ctx.nil V).more.more (fun i => f i.1.2 i.2)) :
    RT₂ M f := by
  intro Γ x y hx hy
  exact h.subst ((RSubst.nil.cons hx).cons hy)

/-! ## Compilation to formulas relativised to `M` -/

namespace Formula
variable {α β : Type}

theorem sat_ex {v : α → V} {φ : Formula (Option α)} :
    φ.ex.sat M v ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv v x) := by
  simp only [ex, sat]
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    exact h fun x hx hs => n ⟨x,hx,hs⟩
  · rintro ⟨x,hx,hs⟩ h
    exact h x hx hs

theorem sat_ren (φ : Formula α) {v : α → V} {w : β → V} (f : α → β)
    (e : ∀ i, w (f i) = v i) : (φ.ren f).sat M w ↔ φ.sat M v := by
  induction φ generalizing β with
  | eq i j => simp only [ren,sat,e]
  | mem i j => simp only [ren,sat,e]
  | neg φ ih => exact not_congr (ih _ e)
  | and φ ψ ih ik => exact and_congr (ih _ e) (ik _ e)
  | all φ ih =>
    simp only [ren,sat]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply ih
    intro i
    cases i with
    | none => rfl
    | some i => exact e i

theorem sat_compare (φ ψ : Formula (Option α))
    (op : Formula (Option (Option α))) (v : α → V) :
    (compare φ ψ op).sat M v ↔
      ∃ x, x ∈ M ∧ ∃ y, y ∈ M ∧ (φ.sat M (extendEnv v x) ∧ ψ.sat M (extendEnv v y) ∧
        op.sat M (extendEnv (extendEnv v x) y)) := by
  simp only [compare,sat_ex,sat]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  exact and_congr (sat_ren _ _ (fun _ => rfl))
    (and_congr (sat_ren _ _ (by intro i; cases i <;> rfl)) Iff.rfl)

end Formula

/-- The names cover the variables of the context (there are no parameters). -/
structure RNames {Γ : Ctx V} {α : Type} (v : Γ.I → α → V) : Prop where
  variableAt : ∀ x, Γ.var x → ∃ a, ∀ i, v i a = x i

omit [ZF V] in
theorem RNames.more {Γ : Ctx V} {α : Type} {v : Γ.I → α → V} (h : RNames (Γ := Γ) v) :
    RNames (Γ := Γ.more) (fun i => extendEnv (v i.1) i.2) := by
  constructor
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact ⟨none,fun _ => rfl⟩
  · obtain ⟨a,ha⟩ := h.variableAt x hx
    exact ⟨some a,fun i => ha i.1⟩

theorem rnames_nil (V : Type) :
    RNames (Γ := Ctx.nil V) (fun _ => (Empty.elim : Empty → V)) :=
  ⟨fun _ h => False.elim h⟩

theorem extendEnv_mem {α : Type} {v : α → V} {y : V} (hv : ∀ a, v a ∈ M) (hy : y ∈ M) :
    ∀ a, extendEnv v y a ∈ M := by
  intro a
  cases a with
  | none => exact hy
  | some a => exact hv a

mutual
theorem RT.compile {M : V} {Γ : Ctx V} {x : Γ.I → V} (d : RT M Γ x)
    {α : Type} {v : Γ.I → α → V} (h : RNames (Γ := Γ) v) :
    ∃ φ : Formula (Option α), ∀ i, Γ.inside M i → (∀ a, v i a ∈ M) →
      ∀ y, y ∈ M → (φ.sat M (extendEnv (v i) y) ↔ y = x i) :=
  match d with
  | .var hx => by
    obtain ⟨a,ha⟩ := h.variableAt _ hx
    exact ⟨.eq none (some a), fun i _ _ y _ => by simp [Formula.sat, extendEnv, ha]⟩
  | .unique hp u => by
    obtain ⟨φ,hφ⟩ := hp.compile h.more
    exact ⟨φ,fun i hi hv y hy =>
      (hφ (i,y) (Ctx.inside_more.mpr ⟨hi,hy⟩) (extendEnv_mem hv hy)).trans ((u i hi).2 y hy)⟩

theorem RP.compile {M : V} {Γ : Ctx V} {p : Γ.I → Prop} (d : RP M Γ p)
    {α : Type} {v : Γ.I → α → V} (h : RNames (Γ := Γ) v) :
    ∃ φ : Formula α, ∀ i, Γ.inside M i → (∀ a, v i a ∈ M) → (φ.sat M (v i) ↔ p i) :=
  match d with
  | .mem hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    refine ⟨.compare a b (.mem (some none) none),?_⟩
    intro i hi hv
    rw [Formula.sat_compare]
    constructor
    · rintro ⟨s,hs,t,ht,h1,h2,h3⟩
      rw [← (ha i hi hv s hs).mp h1, ← (hb i hi hv t ht).mp h2]
      exact h3
    · intro hm
      exact ⟨_,hx.mem_of_inside hi,_,hy.mem_of_inside hi,
        (ha i hi hv _ (hx.mem_of_inside hi)).mpr rfl,
        (hb i hi hv _ (hy.mem_of_inside hi)).mpr rfl,hm⟩
  | .eq hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    refine ⟨.compare a b (.eq (some none) none),?_⟩
    intro i hi hv
    rw [Formula.sat_compare]
    constructor
    · rintro ⟨s,hs,t,ht,h1,h2,h3⟩
      rw [← (ha i hi hv s hs).mp h1, ← (hb i hi hv t ht).mp h2]
      exact h3
    · intro hm
      exact ⟨_,hx.mem_of_inside hi,_,hy.mem_of_inside hi,
        (ha i hi hv _ (hx.mem_of_inside hi)).mpr rfl,
        (hb i hi hv _ (hy.mem_of_inside hi)).mpr rfl,hm⟩
  | .neg hx => by
    obtain ⟨a,ha⟩ := hx.compile h
    exact ⟨a.neg,fun i hi hv => not_congr (ha i hi hv)⟩
  | .and hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.and b,fun i hi hv => and_congr (ha i hi hv) (hb i hi hv)⟩
  | .or hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.or b,fun i hi hv => Formula.sat_or.trans (or_congr (ha i hi hv) (hb i hi hv))⟩
  | .imp hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.imp b,fun i hi hv => Formula.sat_imp.trans (imp_congr (ha i hi hv) (hb i hi hv))⟩
  | .iff hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.equiv b,fun i hi hv =>
      Formula.sat_equiv.trans (iff_congr (ha i hi hv) (hb i hi hv))⟩
  | .all hx => by
    obtain ⟨a,ha⟩ := hx.compile h.more
    exact ⟨a.all,fun i hi hv => forall_congr' fun x => imp_congr_right fun hx' =>
      ha (i,x) (Ctx.inside_more.mpr ⟨hi,hx'⟩) (extendEnv_mem hv hx')⟩
  | .ex hx => by
    obtain ⟨a,ha⟩ := hx.compile h.more
    exact ⟨a.ex,fun i hi hv => Formula.sat_ex.trans (exists_congr fun x =>
      and_congr_right fun hx' => ha (i,x) (Ctx.inside_more.mpr ⟨hi,hx'⟩) (extendEnv_mem hv hx'))⟩
  | .congr hx e => by
    obtain ⟨a,ha⟩ := hx.compile h
    exact ⟨a,fun i hi hv => (ha i hi hv).trans (e i hi)⟩
end

/-! ## Transfer along elementary maps -/

variable {j : V}

/-- Two assignments, the second being the pointwise image of the first under `j`. -/
structure RLink (M j : V) {Γ : Ctx V} {α : Type} (v : Γ.I → α → V) (i i' : Γ.I) : Prop where
  inside : Γ.inside M i
  mem : ∀ a, v i a ∈ M
  image : ∀ a, v i' a = app j (v i a)

theorem RLink.nil (M j : V) :
    RLink M j (Γ := Ctx.nil V) (fun _ => (Empty.elim : Empty → V)) () () :=
  ⟨Ctx.inside_nil _, fun a => a.elim, fun a => a.elim⟩

theorem RLink.more {α : Type} {v : Γ.I → α → V} {i i' : Γ.I} (l : RLink M j v i i')
    {x : V} (hx : x ∈ M) :
    RLink M j (Γ := Γ.more) (fun k => extendEnv (v k.1) k.2) (i,x) (i',app j x) := by
  refine ⟨Ctx.inside_more.mpr ⟨l.inside,hx⟩, extendEnv_mem l.mem hx, ?_⟩
  intro a
  cases a with
  | none => rfl
  | some a => exact l.image a

/-- The general transfer principle: a relativised predicate has the same truth value at an
assignment inside `M` and at its image under an elementary map. -/
theorem Elementary.transfer (e : Elementary M j) {p : Γ.I → Prop} (hp : RP M Γ p)
    {α : Type} {v : Γ.I → α → V} (hn : RNames (Γ := Γ) v) {i i' : Γ.I}
    (l : RLink M j v i i') : p i ↔ p i' := by
  obtain ⟨φ,hφ⟩ := hp.compile hn
  have hv' : ∀ a, v i' a ∈ M := fun a => l.image a ▸ e.1.app (l.mem a)
  have hi' : Γ.inside M i' := by
    intro x hx
    obtain ⟨a,ha⟩ := hn.variableAt x hx
    rw [← ha i']
    exact hv' a
  have e2 := e.2 φ (v i) l.mem
  have e3 : (fun a => app j (v i a)) = v i' := funext fun a => (l.image a).symm
  rw [e3] at e2
  exact (hφ i l.inside l.mem).symm.trans (e2.trans (hφ i' hi' hv'))

/-- Relativised terms commute with elementary maps. -/
theorem Elementary.term (e : Elementary M j) {f : Γ.I → V} (hf : RT M Γ f)
    {α : Type} {v : Γ.I → α → V} (hn : RNames (Γ := Γ) v) {i i' : Γ.I}
    (l : RLink M j v i i') : app j (f i) = f i' :=
  (e.transfer (p := fun k : Γ.more.I => k.2 = f k.1) (.eq .last hf.old) hn.more
    (l.more (hf.mem_of_inside l.inside))).mp rfl

theorem Elementary.transfer₁ (e : Elementary M j) {p : V → Prop} (hp : RD₁ M p) {x : V}
    (hx : x ∈ M) : p x ↔ p (app j x) :=
  e.transfer (Γ := (Ctx.nil V).more) (p := fun i => p i.2) (hp RT.last)
    (rnames_nil V).more ((RLink.nil M j).more hx)

theorem Elementary.transfer₂ (e : Elementary M j) {p : V → V → Prop} (hp : RD₂ M p) {x y : V}
    (hx : x ∈ M) (hy : y ∈ M) : p x y ↔ p (app j x) (app j y) :=
  e.transfer (Γ := (Ctx.nil V).more.more) (p := fun i => p i.1.2 i.2)
    (hp RT.last.old RT.last)
    (rnames_nil V).more.more (((RLink.nil M j).more hx).more hy)

theorem Elementary.transfer₃ (e : Elementary M j) {p : V → V → V → Prop} (hp : RD₃ M p)
    {x y z : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    p x y z ↔ p (app j x) (app j y) (app j z) :=
  e.transfer (Γ := (Ctx.nil V).more.more.more) (p := fun i => p i.1.1.2 i.1.2 i.2)
    (hp RT.last.old.old RT.last.old RT.last)
    (rnames_nil V).more.more.more ((((RLink.nil M j).more hx).more hy).more hz)

theorem Elementary.transfer₄ (e : Elementary M j) {p : V → V → V → V → Prop} (hp : RD₄ M p)
    {x y z w : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M) :
    p x y z w ↔ p (app j x) (app j y) (app j z) (app j w) :=
  e.transfer (Γ := (Ctx.nil V).more.more.more.more)
    (p := fun i => p i.1.1.1.2 i.1.1.2 i.1.2 i.2)
    (hp RT.last.old.old.old RT.last.old.old RT.last.old RT.last)
    (rnames_nil V).more.more.more.more
    (((((RLink.nil M j).more hx).more hy).more hz).more hw)

theorem Elementary.transfer₅ (e : Elementary M j) {p : V → V → V → V → V → Prop}
    (hp : RD₅ M p) {x y z w u : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M)
    (hu : u ∈ M) :
    p x y z w u ↔ p (app j x) (app j y) (app j z) (app j w) (app j u) :=
  e.transfer (Γ := (Ctx.nil V).more.more.more.more.more)
    (p := fun i => p i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2)
    (hp RT.last.old.old.old.old RT.last.old.old.old RT.last.old.old RT.last.old RT.last)
    (rnames_nil V).more.more.more.more.more
    ((((((RLink.nil M j).more hx).more hy).more hz).more hw).more hu)

theorem Elementary.term₁ (e : Elementary M j) {f : V → V} (hf : RT₁ M f) {x : V}
    (hx : x ∈ M) : app j (f x) = f (app j x) :=
  e.term (Γ := (Ctx.nil V).more) (f := fun i => f i.2) (hf RT.last)
    (rnames_nil V).more ((RLink.nil M j).more hx)

theorem Elementary.term₂ (e : Elementary M j) {f : V → V → V} (hf : RT₂ M f) {x y : V}
    (hx : x ∈ M) (hy : y ∈ M) : app j (f x y) = f (app j x) (app j y) :=
  e.term (Γ := (Ctx.nil V).more.more) (f := fun i => f i.1.2 i.2)
    (hf RT.last.old RT.last)
    (rnames_nil V).more.more (((RLink.nil M j).more hx).more hy)

theorem Elementary.term₃ (e : Elementary M j) {f : V → V → V → V} (hf : RT₃ M f)
    {x y z : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    app j (f x y z) = f (app j x) (app j y) (app j z) :=
  e.term (Γ := (Ctx.nil V).more.more.more) (f := fun i => f i.1.1.2 i.1.2 i.2)
    (hf RT.last.old.old RT.last.old RT.last)
    (rnames_nil V).more.more.more ((((RLink.nil M j).more hx).more hy).more hz)

/-! Variants with the definability proof first, for dot notation: `d.transfer e hx`.
(When a proof `d : RD₁ M p` is passed as an explicit argument, Lean may insert implicit
lambdas and then fail to infer `p`; write `@d`, give `(p := …)`, or use these.) -/

theorem RD₁.transfer {p : V → Prop} (hp : RD₁ M p) (e : Elementary M j) {x : V}
    (hx : x ∈ M) : p x ↔ p (app j x) := e.transfer₁ @hp hx

theorem RD₂.transfer {p : V → V → Prop} (hp : RD₂ M p) (e : Elementary M j) {x y : V}
    (hx : x ∈ M) (hy : y ∈ M) : p x y ↔ p (app j x) (app j y) := e.transfer₂ @hp hx hy

theorem RD₃.transfer {p : V → V → V → Prop} (hp : RD₃ M p) (e : Elementary M j) {x y z : V}
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) : p x y z ↔ p (app j x) (app j y) (app j z) :=
  e.transfer₃ @hp hx hy hz

theorem RD₄.transfer {p : V → V → V → V → Prop} (hp : RD₄ M p) (e : Elementary M j)
    {x y z w : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M) :
    p x y z w ↔ p (app j x) (app j y) (app j z) (app j w) := e.transfer₄ @hp hx hy hz hw

theorem RD₅.transfer {p : V → V → V → V → V → Prop} (hp : RD₅ M p) (e : Elementary M j)
    {x y z w u : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M) (hu : u ∈ M) :
    p x y z w u ↔ p (app j x) (app j y) (app j z) (app j w) (app j u) :=
  e.transfer₅ @hp hx hy hz hw hu

theorem RT₁.transfer {f : V → V} (hf : RT₁ M f) (e : Elementary M j) {x : V}
    (hx : x ∈ M) : app j (f x) = f (app j x) := e.term₁ @hf hx

theorem RT₂.transfer {f : V → V → V} (hf : RT₂ M f) (e : Elementary M j) {x y : V}
    (hx : x ∈ M) (hy : y ∈ M) : app j (f x y) = f (app j x) (app j y) := e.term₂ @hf hx hy

theorem RT₃.transfer {f : V → V → V → V} (hf : RT₃ M f) (e : Elementary M j) {x y z : V}
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    app j (f x y z) = f (app j x) (app j y) (app j z) := e.term₃ @hf hx hy hz

/-- Predicates agreeing on `M` are interchangeable. This is how a predicate written with
unbounded quantifiers is replaced by its relativised version. -/
theorem RD₁.congr {p q : V → Prop} (h : RD₁ M p) (e : ∀ x, x ∈ M → (p x ↔ q x)) : RD₁ M q := by
  intro Γ x hx
  exact (h hx).congr fun i hi => e _ (hx.mem_of_inside hi)

theorem RD₂.congr {p q : V → V → Prop} (h : RD₂ M p)
    (e : ∀ x y, x ∈ M → y ∈ M → (p x y ↔ q x y)) : RD₂ M q := by
  intro Γ x y hx hy
  exact (h hx hy).congr fun i hi => e _ _ (hx.mem_of_inside hi) (hy.mem_of_inside hi)

theorem RD₃.congr {p q : V → V → V → Prop} (h : RD₃ M p)
    (e : ∀ x y z, x ∈ M → y ∈ M → z ∈ M → (p x y z ↔ q x y z)) : RD₃ M q := by
  intro Γ x y z hx hy hz
  exact (h hx hy hz).congr fun i hi =>
    e _ _ _ (hx.mem_of_inside hi) (hy.mem_of_inside hi) (hz.mem_of_inside hi)

theorem RD₄.congr {p q : V → V → V → V → Prop} (h : RD₄ M p)
    (e : ∀ x y z w, x ∈ M → y ∈ M → z ∈ M → w ∈ M → (p x y z w ↔ q x y z w)) : RD₄ M q := by
  intro Γ x y z w hx hy hz hw
  exact (h hx hy hz hw).congr fun i hi =>
    e _ _ _ _ (hx.mem_of_inside hi) (hy.mem_of_inside hi) (hz.mem_of_inside hi)
      (hw.mem_of_inside hi)

theorem RD₅.congr {p q : V → V → V → V → V → Prop} (h : RD₅ M p)
    (e : ∀ x y z w u, x ∈ M → y ∈ M → z ∈ M → w ∈ M → u ∈ M → (p x y z w u ↔ q x y z w u)) :
    RD₅ M q := by
  intro Γ x y z w u hx hy hz hw hu
  exact (h hx hy hz hw hu).congr fun i hi =>
    e _ _ _ _ _ (hx.mem_of_inside hi) (hy.mem_of_inside hi) (hz.mem_of_inside hi)
      (hw.mem_of_inside hi) (hu.mem_of_inside hi)

theorem RT₁.congr {f g : V → V} (h : RT₁ M f) (e : ∀ x, x ∈ M → f x = g x) : RT₁ M g := by
  intro Γ x hx
  exact (h hx).congr fun i hi => e _ (hx.mem_of_inside hi)

theorem RT₂.congr {f g : V → V → V} (h : RT₂ M f)
    (e : ∀ x y, x ∈ M → y ∈ M → f x y = g x y) : RT₂ M g := by
  intro Γ x y hx hy
  exact (h hx hy).congr fun i hi => e _ _ (hx.mem_of_inside hi) (hy.mem_of_inside hi)

theorem RT₃.congr {f g : V → V → V → V} (h : RT₃ M f)
    (e : ∀ x y z, x ∈ M → y ∈ M → z ∈ M → f x y z = g x y z) : RT₃ M g := by
  intro Γ x y z hx hy hz
  exact (h hx hy hz).congr fun i hi =>
    e _ _ _ (hx.mem_of_inside hi) (hy.mem_of_inside hi) (hz.mem_of_inside hi)

/-- Values of relativised terms lie in `M`. -/
theorem RT₁.mem {f : V → V} (hf : RT₁ M f) {x : V} (hx : x ∈ M) : f x ∈ M :=
  (hf (Γ := (Ctx.nil V).more) RT.last).mem_of_inside (i := ((),x))
    (Ctx.inside_more.mpr ⟨Ctx.inside_nil _,hx⟩)

theorem RT₂.mem {f : V → V → V} (hf : RT₂ M f) {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    f x y ∈ M :=
  (hf (Γ := (Ctx.nil V).more.more) RT.last.old RT.last).mem_of_inside (i := (((),x),y))
    (Ctx.inside_more.mpr ⟨Ctx.inside_more.mpr ⟨Ctx.inside_nil _,hx⟩,hy⟩)

theorem RT₃.mem {f : V → V → V → V} (hf : RT₃ M f) {x y z : V} (hx : x ∈ M) (hy : y ∈ M)
    (hz : z ∈ M) : f x y z ∈ M :=
  (hf (Γ := (Ctx.nil V).more.more.more) RT.last.old.old RT.last.old RT.last).mem_of_inside
    (i := ((((),x),y),z))
    (Ctx.inside_more.mpr ⟨Ctx.inside_more.mpr ⟨Ctx.inside_more.mpr ⟨Ctx.inside_nil _,hx⟩,hy⟩,hz⟩)

end

/-! ## The tactic `rdefinable`

Syntax-directed proof search for goals `RT M Γ f`, `RP M Γ p`, `RD₁ … RD₅ M p`,
`RT₁ … RT₃ M f` (and their unfolded `∀ {Γ} …` forms). At each step the head of the body
decides:

* a hypothesis that is literally the goal closes it;
* a statement not mentioning the variables at all: `RP.const`;
* `t ∈ M` (the ground set itself): `RT.memM`; `∈`, `=`, `≠`, `⊆`, `¬`, `∧`, `∨`, `↔`, `→`:
  the structural rules (`⊆` uses `RT.sub`, which needs `TransSet M`);
* `∀ x, x ∈ M → …` / `∃ x, x ∈ M ∧ …`: `RP.all` / `RP.ex`; otherwise
  `∀ z, z ∈ t → …` / `∃ z, z ∈ t ∧ …`: `RP.ball` / `RP.bex`, and `∃ z, z ∈ t`: `RT.exMem`
  (these need `TransSet M`);
* any other head constant `c`: the rule named `c_rdf`, if it exists (`∅` uses `Bk.empty_rdf`).
  There is no rule for parameters: a term without variables needs a rule or a hypothesis;
* then `RT.last`, `assumption`, local hypotheses of type `RD₁ M p`, `RT₂ M f`, … (or of the
  form `∀ …, RT/RP …`), weakening by `RT.old` / `RP.old`, and finally unfolding of the head
  constant if it lives in the namespace `Bk`.

Hypotheses of rules that are not definability goals (such as `TransSet M`, or a closure
property of `M`) are side goals: after the search they are closed by `assumption` if
possible, and otherwise returned to the user (identical ones only once), so that
`rdefinable` never fails because of them. All generated terms go through the kernel. -/
section Tactic
open Lean Meta Elab Tactic

private def rArities : List (Name × Nat) :=
  [(``RT₁, 3),(``RT₂, 5),(``RT₃, 7),(``RD₁, 3),(``RD₂, 5),(``RD₃, 7),(``RD₄, 9),(``RD₅, 11)]

private def isRJudgment (t : Expr) : Bool := t.isAppOf ``RT || t.isAppOf ``RP

private def isRGoal (t : Expr) : Bool :=
  isRJudgment t || rArities.any (fun u => t.isAppOf u.1) ||
    (t.isForall && isRJudgment t.getForallBody)

/-- The candidate rules for the head symbol of the body, in the order in which they are tried. -/
private def rdfNames (body : Expr) : MetaM (List Name) := do
  if body.isForall then
    return (if ← isProp body.bindingDomain! then [``RP.imp] else [``RP.all, ``RP.ball])
  let .const c _ := body.getAppFn | return []
  let rules : List Name := match c with
    | ``Membership.mem => [``RT.memM, ``RP.mem]
    | ``Eq => [``RP.eq]
    | ``Ne => [``RT.ne]
    | ``HasSubset.Subset => [``RT.sub]
    | ``Not => [``RP.neg]
    | ``And => [``RP.and]
    | ``Or => [``RP.or]
    | ``Iff => [``RP.iff]
    | ``Exists => [``RP.ex, ``RP.bex, ``RT.exMem]
    | ``EmptyCollection.emptyCollection => [`Bk.empty_rdf]
    | ``ZF.empty => [`Bk.empty_rdf]
    | _ => [c.appendAfter "_rdf"]
  let env ← getEnv
  return rules.filter env.contains

private def rdfTry (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  let s ← Meta.saveState
  try
    return some (← g.apply e)
  catch _ =>
    s.restore
    return none

private def rdfAssumption (g : MVarId) (reducible : Bool := false) : MetaM Bool := do
  let s ← Meta.saveState
  try
    if reducible then withReducible g.assumption else g.assumption
    return true
  catch _ =>
    s.restore
    return false

/-- Local hypotheses that are closure rules: `RD₁ M p`, `RT₂ M f`, … or their unfolded forms. -/
private def rdfLocal (g : MVarId) : MetaM (Option (List MVarId)) := do
  for l in (← getLCtx) do
    if l.isImplementationDetail then continue
    let t := (← instantiateMVars l.type).consumeMData
    if rArities.any (fun u => t.isAppOf u.1) || (t.isForall && isRJudgment t.getForallBody) then
      if let some gs ← rdfTry g l.toExpr then return some gs
  return none

/-- Reduce `(a, b).1` and `(a, b).2`. -/
private def projBeta (e : Expr) : MetaM Expr :=
  Core.transform e (post := fun t =>
    if t.isAppOfArity ``Prod.fst 3 && t.appArg!.isAppOfArity ``Prod.mk 4 then
      return .done (t.appArg!.getArg! 2)
    else if t.isAppOfArity ``Prod.snd 3 && t.appArg!.isAppOfArity ``Prod.mk 4 then
      return .done (t.appArg!.getArg! 3)
    else return .continue)

/-- One step. Returns the new goals and, if a definition had to be unfolded, its name. -/
private def rdfStep (g : MVarId) : MetaM (List MVarId × Option Name) := g.withContext do
  let target := (← instantiateMVars (← g.getType)).consumeMData
  for (c,n) in rArities do
    if target.isAppOf c then return ([(← g.introN n).2], none)
  if target.isForall then return ([(← g.intros).2], none)
  let rt := target.isAppOf ``RT
  unless (rt || target.isAppOf ``RP) && target.getAppNumArgs == 5 do
    throwError "rdefinable: expected a relativised definability goal, got{indentExpr target}"
  let args := target.getAppArgs
  let v := args[0]!
  let zf := args[1]!
  let m := args[2]!
  let Γ := args[3]!.consumeMData
  let f := args[4]!
  let (rules,constant,bodyTag,projection,quantifier,body,shown) ←
    withLocalDeclD `i (← mkAppM ``Ctx.I #[Γ]) fun i => do
      let body := (← Core.betaReduce (mkApp f i)).consumeMData
      return (← rdfNames body, !body.containsFVar i.fvarId!,
        body.getAppFn.constName?.getD Name.anonymous, body.isAppOf ``Prod.snd || body.isProj,
        body.isForall || body.isAppOf ``Exists, body,
        mkApp (target.appFn!) (← mkLambdaFVars #[i] body))
  -- a hypothesis that is literally the goal
  if ← rdfAssumption g (reducible := true) then return ([], none)
  -- statements that do not mention the variables
  if !rt && constant then
    if let some gs ← rdfTry g (mkApp5 (mkConst ``RP.const) v zf m Γ body) then return (gs, none)
  for r in rules do
    if let some gs ← rdfTry g (← mkConstWithFreshMVarLevels r) then return (gs, none)
  if rt && projection then
    if let some gs ← rdfTry g (mkConst ``RT.last) then return (gs, none)
  if ← rdfAssumption g then return ([], none)
  if let some gs ← rdfLocal g then return (gs, none)
  if Γ.isAppOf ``Ctx.more then
    let γ := Γ.appArg!
    let emp := mkApp2 (mkConst ``ZF.empty) v zf
    let f' ← withLocalDeclD `j (← mkAppM ``Ctx.I #[γ]) fun j => do
      let b ← mkAppM ``Prod.mk #[j,emp]
      mkLambdaFVars #[j] (← projBeta (← Core.betaReduce (mkApp f b)))
    if let some gs ← rdfTry g (mkApp5 (mkConst (if rt then ``RT.old else ``RP.old)) v zf m γ f')
      then return (gs, none)
  if !bodyTag.isAnonymous && (privateToUserName bodyTag).getRoot == `Bk then
    try return ([← Lean.Meta.unfoldTarget g bodyTag], some bodyTag) catch _ => pure ()
  let mut msg := m!"rdefinable: no rule for{indentExpr shown}"
  unless rules.isEmpty do
    msg := msg ++ m!"\nThe rules {rules} do not apply."
  if quantifier then
    msg := msg ++ m!"\nQuantifiers must be bounded by the ground set (`∀ x, x ∈ M → …`, \
      `∃ x, x ∈ M ∧ …`) or by a term not containing the bound variable \
      (`∀ z, z ∈ t → …`, `∃ z, z ∈ t ∧ …`)."
  else if rt && constant then
    msg := msg ++ m!"\nThe term does not depend on the variables; there are no parameters in \
      the relativised calculus, so it needs a rule `c_rdf` or a hypothesis of this form."
  else if !bodyTag.isAnonymous && rules.isEmpty then
    msg := msg ++ m!"\nThere is no rule named `{bodyTag.appendAfter "_rdf"}`."
  throwError msg

private structure RdfState where
  side : Array MVarId := #[]
  steps : Nat := 0

private partial def rdfSolve (g : MVarId) : StateT RdfState MetaM Unit := do
  if ← g.isAssigned then return
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if isRGoal t then
    modify fun s => { s with steps := s.steps + 1 }
    if (← get).steps > 200000 then throwError "rdefinable: too many steps"
    let (gs, unfolded) ← rdfStep g
    match unfolded with
    | none => for h in gs do rdfSolve h
    | some c =>
      try
        for h in gs do rdfSolve h
      catch e =>
        throwError "{e.toMessageData}\n(after unfolding `{c}`, which has no rule \
          `{c.appendAfter "_rdf"}`)"
  else
    modify fun s => { s with side := s.side.push g }

/-- Proves `RT M Γ f`, `RP M Γ p`, `RD₁ … RD₅ M p`, `RT₁ … RT₃ M f` by structural rules,
rules named `c_rdf`, hypotheses, weakening and unfolding of `Bk.` definitions. Side
conditions of rules that are not closed by `assumption` remain as goals. -/
elab "rdefinable" : tactic => liftMetaTactic fun g => do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless isRGoal t do
    throwError "rdefinable: expected a relativised definability goal, got{indentExpr t}"
  let ((), s) ← (rdfSolve g).run {}
  let mut rest : Array MVarId := #[]
  for h in s.side do
    if ← h.isAssigned then continue
    let ht ← instantiateMVars (← h.getType)
    let hl := (← h.getDecl).lctx
    -- propositions: by assumption, or by an identical side goal that is already pending
    if ← h.withContext (isProp ht) then
      if ← rdfAssumption h then continue
      let mut merged := false
      for h0 in rest do
        if merged then break
        if (← h0.getDecl).lctx.isSubPrefixOf hl && (← instantiateMVars (← h0.getType)) == ht then
          h.assign (mkMVar h0)
          merged := true
      if merged then continue
    rest := rest.push h
  return rest.toList

end Tactic

/-! ## Tests -/
section Test
variable {V : Type} [ZF V] {M j x : V}

example (hM : TransSet M) :
    RD₂ M (fun x y => ∀ z, z ∈ x → ∃ w, w ∈ M ∧ z ∈ w ∧ w ∈ y) := by
  rdefinable

example (hM : TransSet M) :
    RD₁ M (fun x => ∀ y, y ∈ M → (y ∈ x → ∀ z, z ∈ y → z ∈ x)) := by
  rdefinable

/-- An elementary map of a transitive set preserves transitivity of its elements. -/
theorem Elementary.transSet (e : Elementary M j) (hM : TransSet M) (hx : x ∈ M) :
    TransSet x ↔ TransSet (app j x) := by
  have d : RD₁ M (fun x => ∀ y, y ∈ M → (y ∈ x → ∀ z, z ∈ y → z ∈ x)) := by rdefinable
  have key : ∀ u, u ∈ M → (TransSet u ↔ ∀ y, y ∈ M → (y ∈ u → ∀ z, z ∈ y → z ∈ u)) :=
    fun u hu => ⟨fun h y _ hy => h y hy, fun h y hy => h y (hM u hu y hy) hy⟩
  exact (key x hx).trans ((e.transfer₁ @d hx).trans (key _ (e.1.app hx)).symm)

/-- The same, with the unbounded definition handled by unfolding and bounded quantifiers. -/
example (e : Elementary M j) (hM : TransSet M) (hx : x ∈ M) :
    TransSet x ↔ TransSet (app j x) :=
  e.transfer₁ (p := TransSet) (by rdefinable) hx

-- replacing an unbounded definition by a relativised one that agrees with it on `M`
example (hM : TransSet M) : RD₁ M (fun x => ∀ y, y ⊆ x → y ∈ x → y = ∅ ∨ ∃ z, z ∈ y) := by
  have d : RD₁ M (fun x => ∀ y, y ∈ M → (y ⊆ x → y ∈ x → ¬ (∀ z, z ∈ M → z ∉ y) →
      ∃ z, z ∈ y)) := by rdefinable
  apply d.congr
  intro u hu
  have key : ∀ y, y ∈ u → ((∀ z, z ∈ M → z ∉ y) ↔ y = ∅) := fun y hy =>
    ⟨fun h => ext fun z => ⟨fun hz => (h z (hM y (hM u hu y hy) z hz) hz).elim,
      fun hz => (not_mem_empty z hz).elim⟩, fun h z _ => h ▸ not_mem_empty z⟩
  constructor
  · intro h y hs hy
    exact Classical.or_iff_not_imp_left.mpr fun ne =>
      h y (hM u hu y hy) hs hy fun a => ne ((key y hy).mp a)
  · intro h y _ hs hy ne
    exact (h y hs hy).elim (fun e => (ne ((key y hy).mpr e)).elim) id

-- side conditions that are not available are returned to the user
example (hM : TransSet M) : RD₁ M (fun x => ∀ z, z ∈ x → z ⊆ x) := by
  rdefinable

example : TransSet M → RD₁ M (fun x => ∀ z, z ∈ x → z ⊆ x) := by
  intro hM
  rdefinable

example (h : True ∧ TransSet M) : RD₁ M (fun x => ∀ z, z ∈ x → z ⊆ x) := by
  rdefinable
  exact h.2

-- local closure hypotheses, constants, membership in the ground set, weakening
example (hM : TransSet M) {p : V → V → Prop} {f : V → V} {c : V} (hp : RD₂ M p)
    (hf : RT₁ M f) :
    RD₂ M (fun x y => ∃ z, z ∈ M ∧ p (f z) x ∧ (Ord c → x ∈ M) ∧
      ∀ w, w ∈ f y → p w (f (f z)) ∨ w ≠ z ∧ w ∉ x) := by
  rdefinable

example {f : V → V → V → V} (hf : RT₃ M f) : RT₃ M (fun x y z => f z (f y x x) y) := by
  rdefinable

example {p : V → V → V → V → V → Prop} (hp : RD₅ M p) :
    RD₄ M (fun x y z w => ∃ u, u ∈ M ∧ p u x y w z) := by
  rdefinable

end Test

end Bk
