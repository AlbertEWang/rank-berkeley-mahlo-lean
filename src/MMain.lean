import MApex
import MMahlo
import MBdd
import MFork
import MInternal
import MCoding

/-!
# Rank Berkeley cardinals give arbitrarily high weakly Mahlo cardinals

Assembly of the modules.  The statement at the end, unfolded:

* `RankBerkeley lam`: `lam` is a nonzero ordinal and for all `α < lam ≤ β` there is `j : V_β → V_β`,
  elementary with respect to the model's own satisfaction relation (`IElem`), with `α < crit j < lam`.
* `WeaklyMahlo κ`: `κ` is a regular uncountable cardinal and every club subset of `κ` contains a
  regular uncountable cardinal.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-- Stage A: for a good class with the two-parameter fixing property above `a`, there is a weakly
Mahlo cardinal above `a`. -/
theorem stageA {C : V → V → Prop} {a : V} (hC : GoodClass C) (ha : Ord a) (hfp : FP2 C a) :
    ∃ κ : V, a ∈ κ ∧ WeaklyMahlo κ := by
  have h1 : ¬ ∀ x : V, Ord x → BddIm C a x := not_all_bdd hC ha hfp
  obtain ⟨x, hx⟩ := Classical.not_forall.mp h1
  have hx' : Ord x ∧ ¬ BddIm C a x :=
    ⟨Classical.byContradiction fun hn => hx fun ho => (hn ho).elim,
     fun hb => hx fun _ => hb⟩
  obtain ⟨κ, L, d, σ, e, τ, hA⟩ := apex_of_cand hC ha hfp (cand_of_unbdd hC ha hx'.1 hx'.2)
  exact ⟨κ, hA.mahlo⟩

/-- A rank Berkeley cardinal bounds critical points of internally elementary maps of all limit
levels above it. -/
theorem protoRank_of_rankBerkeley {lam : V} (h : RankBerkeley lam) : ProtoRank CInt lam := by
  obtain ⟨ho, hne, hr⟩ := h
  refine ⟨ho, fun β hβ hlβ => ?_⟩
  obtain ⟨j, c, hj, hc, _, hcl⟩ :=
    hr ∅ (ho.empty_mem hne) β hβ.ord (hβ.ord.mem_subset hlβ)
  exact ⟨j, c, ⟨hβ, hj⟩, hc, hcl⟩

/-- Main theorem for the class of internally elementary maps, from the weak ("proto") form of the
hypothesis: critical points below `lam` at every limit level above `lam`. -/
theorem protoRank_weaklyMahlo {lam : V} (h : ProtoRank CInt lam) :
    ∀ a : V, Ord a → ∃ κ : V, a ∈ κ ∧ WeaklyMahlo κ := by
  intro a ha
  have key : ∀ a' : V, Ord a' → lam ⊆ a' → ∃ κ : V, a' ∈ κ ∧ WeaklyMahlo κ := fun a' ha' hl =>
    stageA CInt_good ha' (fp2_of_protoRank CInt_good CInt_restr h ha' hl)
  rcases Ord.subset_total ha h.1 with hs | hs
  · obtain ⟨κ, hκ, hm⟩ := key lam h.1 (fun _ hz => hz)
    exact ⟨κ, hm.1.1.1.subset_mem ha hκ hs, hm⟩
  · exact key a ha hs

/-- **Main theorem.** If there is a rank Berkeley cardinal then there are arbitrarily high weakly
Mahlo cardinals. -/
theorem rankBerkeley_weaklyMahlo {lam : V} (h : RankBerkeley lam) :
    ∀ a : V, Ord a → ∃ κ : V, a ∈ κ ∧ WeaklyMahlo κ :=
  protoRank_weaklyMahlo (protoRank_of_rankBerkeley h)

end
end Bk

#print axioms Bk.stageA
#print axioms Bk.rankBerkeley_weaklyMahlo
