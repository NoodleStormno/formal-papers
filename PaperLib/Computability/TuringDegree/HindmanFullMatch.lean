/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TuringDegree.HindmanHalfMatch

import TauCeti.Computability.Primrec.List

/-!
# Effective Towsner Color Elimination vs. Full-Matching Dichotomy (Lemma 2.6)

This module formalizes Lemma 2.6 of Henry Towsner, *A Simple Proof and Some Difficult Examples for
Hindman's Theorem*, *Notre Dame Journal of Formal Logic* **53** (2012), no. 1, 53–65, together with
the coloring-enrichment combinators used in both Lemma 2.6 and Theorem 2.8.

Given an oracle `O : Set ℕ` and an `O`-program `ec₀` computing an `R`-bounded coloring `c₀` on
$\mathbb{N}_+$, the `O.jump.jump`-program `stage26Code ec₀ R` iterates Towsner's Lemma 2.5 while
keeping every stage block sequence `T_m` and enriched coloring `c_m` at oracle level `O` (zero
additional jumps). At level `O.jump.jump.jump` (`+3` jumps), `lemma26HasFullMatchCode ec₀ R`
decides between:
- **Branch B (Full-Matching)**: `lemma26FindStageCode ec₀ R` finds a stage `m` whose cumulative
  finite set `U_{m+1}` full-matches the `O`-computable block sequence `T_{m+1}` (0 extra jumps for
  the resulting block sequence `T_{m+1}`!).
- **Branch A (Color Elimination)**: some color `q < R` makes the `O.jump.jump`-computable
  avoidance tree `avoidTree26Code ec₀ R q` infinite, and `leftmostPathCode` yields an explicit
  `O.jump.jump.jump`-program for a block sequence `h` avoiding `q` on all finite sums, reducing the
  palette size from `R` to `R - 1`.

All definitions and theorems live in `namespace PaperLib.Computability` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Computability

namespace PaperLib.Computability

open Encodable Denumerable TauCeti.Oracle.Single

private lemma pfun_bind_some {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a :=
  Part.bind_some a (fun x ↦ f x)

/-! ### 1. Full-matching predicate and coloring-enrichment combinators -/

/-- A finite list `U` full-matches `s` under coloring `c` if some `u ∈ U` satisfies
`c s = c u` and `c s = c (u + s)`. -/
def FullMatches (c : ℕ → ℕ) (U : List ℕ) (s : ℕ) : Prop :=
  ∃ u ∈ U, c s = c u ∧ c s = c (u + s)

theorem fullMatches_iff {c : ℕ → ℕ} {U : List ℕ} {s : ℕ} :
    FullMatches c U s ↔ ∃ u ∈ U, c s = c u ∧ c s = c (u + s) := by rfl

/-- Remove color `q` from a palette `{0, ..., R - 1}` by shifting colors above `q` down by `1`. -/
def reindexColor (q col : ℕ) : ℕ :=
  if col < q then col else col - 1

theorem reindexColor_def (q col : ℕ) :
    reindexColor q col = if col < q then col else col - 1 := by rfl

theorem primrec₂_reindexColor : Primrec₂ reindexColor :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst) Primrec.snd
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

theorem reindexColor_lt {q col R : ℕ} (hq : q < R) (hcol : col < R) (hne : col ≠ q) :
    reindexColor q col < R - 1 := by
  dsimp only [reindexColor]
  split_ifs <;> omega

theorem reindexColor_injOn {q a b : ℕ} (ha : a ≠ q) (hb : b ≠ q)
    (heq : reindexColor q a = reindexColor q b) : a = b := by
  dsimp only [reindexColor] at heq
  split_ifs at heq <;> omega

private lemma primrec_reindexPair : Primrec fun p : ℕ ↦ reindexColor p.unpair.1 p.unpair.2 :=
  primrec₂_reindexColor.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

/-- Pull back a coloring `ec` along a block sequence `eh` and re-index by dropping color `q`. -/
noncomputable def reindexPullbackCode (q : ℕ) (ec eh : Code) : Code :=
  Code.comp (Code.curry (primCode primrec_reindexPair) q) (Code.comp ec (evalMaskCode eh))

theorem primrec_reindexPullbackCode :
    Primrec fun p : ℕ × Code × Code ↦ reindexPullbackCode p.1 p.2.1 p.2.2 :=
  Code.primrec₂_comp.comp
    (Code.primrec₂_curry.comp (Primrec.const (primCode primrec_reindexPair)) Primrec.fst)
    (Code.primrec₂_comp.comp (Primrec.fst.comp Primrec.snd)
      (primrec_evalMaskCode.comp (Primrec.snd.comp Primrec.snd)))

theorem eval_reindexPullbackCode {O : Set ℕ} {q : ℕ} {ec eh : Code} {c h : ℕ → ℕ}
    (hc : ∀ x, Code.eval O.oracle ec x = Part.some (c x))
    (hh : ∀ k, Code.eval O.oracle eh k = Part.some (h k)) (e : ℕ) :
    Code.eval O.oracle (reindexPullbackCode q ec eh) e =
      Part.some (reindexColor q (c (evalMask h e))) := by
  rw [reindexPullbackCode, Code.eval_comp, Code.eval_comp, eval_evalMaskCode hh, pfun_bind_some,
    hc, pfun_bind_some, Code.eval_curry, eval_primCode, Nat.unpair_pair]

private lemma primrec_hmQueries :
    Primrec fun q : ℕ ↦
      let B : List ℕ := ofNat (List ℕ) q.unpair.1
      let x : ℕ := q.unpair.2
      encode (x :: B.map (· + x)) :=
  Primrec.encode.comp <|
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).to₂)

private lemma primrec_hmComb :
    Primrec fun p : ℕ ↦
      let R : ℕ := p.unpair.1.unpair.1
      let ys : List ℕ := ofNat (List ℕ) p.unpair.2
      let c0 : ℕ := ys.getD 0 0
      let idx : ℕ := ys.tail.findIdx (· == c0)
      idx * R + c0 := by
  have hR : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hys : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hc0 : Primrec fun p : ℕ ↦ (ofNat (List ℕ) p.unpair.2).getD 0 0 :=
    (Primrec.list_getD 0).comp hys (Primrec.const 0)
  have hidx : Primrec fun p : ℕ ↦
      (ofNat (List ℕ) p.unpair.2).tail.findIdx (· == (ofNat (List ℕ) p.unpair.2).getD 0 0) :=
    Primrec.list_findIdx (Primrec.list_tail.comp hys)
      (Primrec.beq.comp Primrec.snd (hc0.comp Primrec.fst)).to₂
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp hidx hR) hc0

/-- Enriched half-matching coloring program at the SAME oracle level: given `ec` (for `c`),
`eg` (for `g`), finite set `B`, and palette bound `R`, computes `e ↦ idx * R + c (evalMask g e)`
where `idx` is the least index with `c (B[idx] + evalMask g e) = c (evalMask g e)`. -/
noncomputable def enrichHalfMatchCode (ec eg : Code) (B : List ℕ) (R : ℕ) : Code :=
  Code.comp
    (queryBatchCode
      (Code.comp (primCode primrec_hmQueries)
        (Code.pair (constCode (encode B)) Code.right))
      (primCode primrec_hmComb)
      ec)
    (Code.pair (constCode R) (evalMaskCode eg))

theorem primrec_enrichHalfMatchCode :
    Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦
      enrichHalfMatchCode p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hec : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have heg : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hB : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hR : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦
      Code.comp (primCode primrec_hmQueries)
        (Code.pair (constCode (encode p.2.1)) Code.right) :=
    Code.primrec₂_comp.comp (Primrec.const (primCode primrec_hmQueries))
      (Code.primrec₂_pair.comp (primrec_constCode.comp (Primrec.encode.comp hB))
        (Primrec.const Code.right))
  have hqb := primrec_queryBatchCode.comp
    (Primrec.pair (Primrec.pair hq (Primrec.const (primCode primrec_hmComb))) hec)
  have harg := Code.primrec₂_pair.comp (primrec_constCode.comp hR)
    (primrec_evalMaskCode.comp heg)
  exact Code.primrec₂_comp.comp hqb harg

/-- Semantic correctness of `enrichHalfMatchCode`. -/
theorem eval_enrichHalfMatchCode {O : Set ℕ} {ec eg : Code} {c g : ℕ → ℕ}
    (hc : ∀ x, Code.eval O.oracle ec x = Part.some (c x))
    (hg : ∀ k, Code.eval O.oracle eg k = Part.some (g k))
    (B : List ℕ) (R : ℕ) :
    ∃ c' : ℕ → ℕ,
      (∀ e, Code.eval O.oracle (enrichHalfMatchCode ec eg B R) e = Part.some (c' e)) ∧
      (∀ e, c (evalMask g e) < R → HalfMatches c B (evalMask g e) →
        ∃ (idx : ℕ) (hidx : idx < B.length),
          c' e = idx * R + c (evalMask g e) ∧
          c' e < B.length * R ∧
          c (B[idx]'hidx + evalMask g e) = c (evalMask g e)) := by
  let c' : ℕ → ℕ := fun e ↦
    let x := evalMask g e
    let idx := (B.map fun b ↦ c (b + x)).findIdx (· == c x)
    idx * R + c x
  refine ⟨c', fun e ↦ ?_, fun e hlt hhm ↦ ?_⟩
  · let x := evalMask g e
    rw [enrichHalfMatchCode, Code.eval_comp, Code.eval_pair, eval_constCode, eval_evalMaskCode hg]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some]
    refine eval_queryBatchCode (q := x :: B.map (· + x)) (f := c) ?_ (fun u _ ↦ hc u) ?_
    · rw [Code.eval_comp, Code.eval_pair, eval_constCode, Code.eval_right]
      simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
      rw [pfun_bind_some, eval_primCode, Nat.unpair_pair, Nat.unpair_pair, ofNat_encode]
    · rw [eval_primCode]
      simp only [Nat.unpair_pair, ofNat_encode, List.map_cons, List.map_map, List.getD_cons_zero,
        List.tail_cons, Function.comp_def, c', x]
  · let x := evalMask g e
    let rs := B.map fun b ↦ c (b + x)
    obtain ⟨b, hb, hcb⟩ := halfMatches_iff.mp hhm
    have hex : ∃ y ∈ rs, (y == c x) = true :=
      ⟨c (b + x), List.mem_map.mpr ⟨b, hb, rfl⟩, beq_iff_eq.mpr hcb.symm⟩
    have hidx_lt : rs.findIdx (· == c x) < rs.length := List.findIdx_lt_length.mpr hex
    have hidx_B : rs.findIdx (· == c x) < B.length := by simpa [rs] using hidx_lt
    have hspec : (rs[rs.findIdx (· == c x)] == c x) = true := List.findIdx_getElem (w := hidx_lt)
    have heq_col : c (B[rs.findIdx (· == c x)]'hidx_B + x) = c x := by
      simpa [rs, beq_iff_eq] using hspec
    refine ⟨rs.findIdx (· == c x), hidx_B, rfl, ?_, heq_col⟩
    have hmul : (rs.findIdx (· == c x) + 1) * R ≤ B.length * R := Nat.mul_le_mul_right R hidx_B
    have hlt' : c x < R := hlt
    have hadd : rs.findIdx (· == c x) * R + c x < (rs.findIdx (· == c x) + 1) * R := by
      rw [Nat.add_mul, one_mul]; omega
    exact lt_of_lt_of_le hadd hmul

private lemma primrec_fmQueries :
    Primrec fun q : ℕ ↦
      let U : List ℕ := ofNat (List ℕ) q.unpair.1
      let x : ℕ := q.unpair.2
      encode (x :: (U ++ U.map (· + x))) := by
  have hU : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair)
  have hx : Primrec fun q : ℕ ↦ q.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hmap : Primrec fun q : ℕ ↦ (ofNat (List ℕ) q.unpair.1).map (· + q.unpair.2) :=
    Primrec.list_map hU (Primrec.nat_add.comp Primrec.snd (hx.comp Primrec.fst)).to₂
  exact Primrec.encode.comp (Primrec.list_cons.comp hx (Primrec.list_append.comp hU hmap))

private lemma primrec_fmComb :
    Primrec fun p : ℕ ↦
      let R : ℕ := p.unpair.1.unpair.1.unpair.1
      let k : ℕ := p.unpair.1.unpair.1.unpair.2
      let ys : List ℕ := ofNat (List ℕ) p.unpair.2
      let c0 : ℕ := ys.getD 0 0
      let cU : List ℕ := ys.tail.take k
      let cUx : List ℕ := ys.tail.drop k
      let idx : ℕ := (List.range k).findIdx fun i ↦ cU.getD i 0 == c0 && cUx.getD i 0 == c0
      idx * R + c0 := by
  have hR : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
  have hk : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
  have hys : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hc0 : Primrec fun p : ℕ ↦ (ofNat (List ℕ) p.unpair.2).getD 0 0 :=
    (Primrec.list_getD 0).comp hys (Primrec.const 0)
  have hcU : Primrec fun p : ℕ ↦
      (ofNat (List ℕ) p.unpair.2).tail.take p.unpair.1.unpair.1.unpair.2 :=
    Primrec.list_take.comp hk (Primrec.list_tail.comp hys)
  have hcUx : Primrec fun p : ℕ ↦
      (ofNat (List ℕ) p.unpair.2).tail.drop p.unpair.1.unpair.1.unpair.2 :=
    Primrec.list_drop.comp hk (Primrec.list_tail.comp hys)
  have htest : Primrec₂ fun (p : ℕ) (i : ℕ) ↦
      ((ofNat (List ℕ) p.unpair.2).tail.take p.unpair.1.unpair.1.unpair.2).getD i 0 ==
        (ofNat (List ℕ) p.unpair.2).getD 0 0 &&
      ((ofNat (List ℕ) p.unpair.2).tail.drop p.unpair.1.unpair.1.unpair.2).getD i 0 ==
        (ofNat (List ℕ) p.unpair.2).getD 0 0 :=
    Primrec.and.comp
      (Primrec.beq.comp ((Primrec.list_getD 0).comp (hcU.comp Primrec.fst) Primrec.snd)
        (hc0.comp Primrec.fst))
      (Primrec.beq.comp ((Primrec.list_getD 0).comp (hcUx.comp Primrec.fst) Primrec.snd)
        (hc0.comp Primrec.fst))
  have hidx := Primrec.list_findIdx (Primrec.list_range.comp hk) htest
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp hidx hR) hc0

/-- Enriched full-matching coloring program at the SAME oracle level (used in Theorem 2.8):
computes `e ↦ idx * R + c (evalMask g e)` where `idx` is the least index with
`c U[idx] = c (evalMask g e) ∧ c (U[idx] + evalMask g e) = c (evalMask g e)`. -/
noncomputable def enrichFullMatchCode (ec eg : Code) (U : List ℕ) (R : ℕ) : Code :=
  Code.comp
    (queryBatchCode
      (Code.comp (primCode primrec_fmQueries)
        (Code.pair (constCode (encode U)) Code.right))
      (primCode primrec_fmComb)
      ec)
    (Code.pair (constCode (Nat.pair R U.length)) (evalMaskCode eg))

theorem primrec_enrichFullMatchCode :
    Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦
      enrichFullMatchCode p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hec : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have heg : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hU : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hR : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : (Code × Code) × (List ℕ × ℕ) ↦
      Code.comp (primCode primrec_fmQueries)
        (Code.pair (constCode (encode p.2.1)) Code.right) :=
    Code.primrec₂_comp.comp (Primrec.const (primCode primrec_fmQueries))
      (Code.primrec₂_pair.comp (primrec_constCode.comp (Primrec.encode.comp hU))
        (Primrec.const Code.right))
  have hqb := primrec_queryBatchCode.comp
    (Primrec.pair (Primrec.pair hq (Primrec.const (primCode primrec_fmComb))) hec)
  have harg := Code.primrec₂_pair.comp
    (primrec_constCode.comp (Primrec₂.natPair.comp hR (Primrec.list_length.comp hU)))
    (primrec_evalMaskCode.comp heg)
  exact Code.primrec₂_comp.comp hqb harg

/-- Semantic correctness of `enrichFullMatchCode`. -/
theorem eval_enrichFullMatchCode {O : Set ℕ} {ec eg : Code} {c g : ℕ → ℕ}
    (hc : ∀ x, Code.eval O.oracle ec x = Part.some (c x))
    (hg : ∀ k, Code.eval O.oracle eg k = Part.some (g k))
    (U : List ℕ) (R : ℕ) :
    ∃ c' : ℕ → ℕ,
      (∀ e, Code.eval O.oracle (enrichFullMatchCode ec eg U R) e = Part.some (c' e)) ∧
      (∀ e, c (evalMask g e) < R → FullMatches c U (evalMask g e) →
        ∃ (idx : ℕ) (hidx : idx < U.length),
          c' e = idx * R + c (evalMask g e) ∧
          c' e < U.length * R ∧
          c (U[idx]'hidx) = c (evalMask g e) ∧
          c (U[idx]'hidx + evalMask g e) = c (evalMask g e)) := by
  let test : ℕ → ℕ → Bool := fun x i ↦
    ((U.map c).getD i 0 == c x) && ((U.map fun u ↦ c (u + x)).getD i 0 == c x)
  let c' : ℕ → ℕ := fun e ↦
    let x := evalMask g e
    ((List.range U.length).findIdx (test x)) * R + c x
  refine ⟨c', fun e ↦ ?_, fun e hlt hfm ↦ ?_⟩
  · let x := evalMask g e
    rw [enrichFullMatchCode, Code.eval_comp, Code.eval_pair, eval_constCode, eval_evalMaskCode hg]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some]
    refine eval_queryBatchCode (q := x :: (U ++ U.map (· + x))) (f := c) ?_ (fun u _ ↦ hc u) ?_
    · rw [Code.eval_comp, Code.eval_pair, eval_constCode, Code.eval_right]
      simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
      rw [pfun_bind_some, eval_primCode, Nat.unpair_pair, Nat.unpair_pair, ofNat_encode]
    · rw [eval_primCode]
      simp only [Nat.unpair_pair, ofNat_encode, List.map_cons, List.map_append, List.map_map,
        List.getD_cons_zero, List.tail_cons, Function.comp_def]
      have hlen : (U.map c).length = U.length := List.length_map _
      have htake : (U.map c ++ U.map fun u ↦ c (u + x)).take U.length = U.map c := by
        rw [List.take_left' hlen]
      have hdrop : (U.map c ++ U.map fun u ↦ c (u + x)).drop U.length =
          U.map fun u ↦ c (u + x) := by
        rw [List.drop_left' hlen]
      simp only [htake, hdrop, c', test, x]
  · let x := evalMask g e
    obtain ⟨u, hu, hc1, hc2⟩ := hfm
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hu
    have hti₀ : test x i₀ = true := by
      simp only [test, Bool.and_eq_true, beq_iff_eq, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi₀, Option.map_some, Option.getD_some]
      exact ⟨hc1.symm, hc2.symm⟩
    have hex : ∃ i ∈ List.range U.length, test x i = true :=
      ⟨i₀, List.mem_range.mpr hi₀, hti₀⟩
    let idx := (List.range U.length).findIdx (test x)
    have hidx_lt : idx < (List.range U.length).length := List.findIdx_lt_length.mpr hex
    have hidx_U : idx < U.length := by simpa using hidx_lt
    have hspec : test x (List.range U.length)[idx] = true := List.findIdx_getElem (w := hidx_lt)
    rw [List.getElem_range] at hspec
    simp only [test, Bool.and_eq_true, beq_iff_eq, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hidx_U, Option.map_some,
      Option.getD_some] at hspec
    refine ⟨idx, hidx_U, rfl, ?_, hspec.1, hspec.2⟩
    have hmul : (idx + 1) * R ≤ U.length * R := Nat.mul_le_mul_right R hidx_U
    have hlt' : c x < R := hlt
    have hadd : idx * R + c x < (idx + 1) * R := by
      rw [Nat.add_mul, one_mul]; omega
    exact lt_of_lt_of_le hadd hmul

/-! ### 2. Stage-26 half-matching iteration in `O.jump.jump` -/

/-- State tuple at stage `m` of Towsner's Lemma 2.6: `((eT, ec), (R, M), (U, B))`. -/
abbrev Stage26State := ((Code × Code) × (ℕ × ℕ)) × (List ℕ × List ℕ)

/-- Initial stage-26 state for an `O`-program `ec₀` with color bound `R`. -/
noncomputable def stage26Init (ec₀ : Code) (R : ℕ) : Stage26State :=
  (((twoPowSeqCode, ec₀), (R, 0)), ([], []))

private lemma primrec_st26Call1 :
    Primrec fun s : ℕ ↦
      let st : Stage26State := ofNat Stage26State s
      Nat.pair (encode (lemma25SearchCode st.1.1.2)) 0 :=
  Primrec₂.natPair.comp
    (Primrec.encode.comp (primrec_lemma25SearchCode.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.ofNat Stage26State))))))
    (Primrec.const 0)

private lemma primrec_st26Call2 :
    Primrec fun s1 : ℕ ↦
      let st : Stage26State := ofNat Stage26State s1.unpair.1
      let BtildeEnc : ℕ := s1.unpair.2.unpair.1
      Nat.pair (encode (liftCode (liftCode (evalMaskCode st.1.1.1)))) BtildeEnc :=
  Primrec₂.natPair.comp
    (Primrec.encode.comp (primrec_liftCode.comp (primrec_liftCode.comp
      (primrec_evalMaskCode.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
        ((Primrec.ofNat Stage26State).comp (Primrec.fst.comp Primrec.unpair)))))))))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

private lemma primrec_st26Call3 :
    Primrec fun s2 : ℕ ↦
      let st : Stage26State := ofNat Stage26State s2.unpair.1.unpair.1
      let Mtilde : ℕ := s2.unpair.1.unpair.2.unpair.2
      Nat.pair (encode (liftCode (liftCode st.1.1.1))) (Mtilde - 1) :=
  Primrec₂.natPair.comp
    (Primrec.encode.comp (primrec_liftCode.comp (primrec_liftCode.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
        ((Primrec.ofNat Stage26State).comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))))))))
    (Primrec.nat_sub.comp
      (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
      (Primrec.const 1))

private noncomputable def st26Combine
    (q : (Stage26State × (List ℕ × ℕ)) × (List ℕ × ℕ)) : Stage26State :=
  let st := q.1.1
  let Btilde := q.1.2.1
  let Mtilde := q.1.2.2
  let Bnext := q.2.1
  let tLast := q.2.2
  let eg : Code := halfMatchSeqCode st.1.1.2 Btilde Mtilde
  let eT' : Code := compBlockSeqCode st.1.1.1 eg
  let ec' : Code := enrichHalfMatchCode st.1.1.2 eg Btilde st.1.2.1
  let R' : ℕ := Btilde.length * st.1.2.1
  let M' : ℕ := Nat.log 2 tLast + 1
  let U' : List ℕ :=
    if st.2.1 = [] then Bnext
    else st.2.1 ++ Bnext ++ (st.2.1.flatMap fun u ↦ Bnext.map (u + ·))
  (((eT', ec'), (R', M')), (U', Bnext))

private lemma primrec_st26Combine : Primrec st26Combine := by
  have hst : Primrec fun q : (Stage26State × (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hBt : Primrec fun q : (Stage26State × (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hMt : Primrec fun q : (Stage26State × (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hBn : Primrec fun q : (Stage26State × (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have htLast : Primrec fun q : (Stage26State × (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have heT := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hst))
  have hec := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp hst))
  have hRm := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hst))
  have hUm := Primrec.fst.comp (Primrec.snd.comp hst)
  have heg := primrec_halfMatchSeqCode.comp ((hec.pair hBt).pair hMt)
  have heT' := primrec₂_compBlockSeqCode.comp heT heg
  have hec' := primrec_enrichHalfMatchCode.comp ((hec.pair heg).pair (hBt.pair hRm))
  have hR' := Primrec.nat_mul.comp (Primrec.list_length.comp hBt) hRm
  have hM' := Primrec.succ.comp (primrec_log_two.comp htLast)
  have hcross := Primrec.list_flatMap hUm
    (Primrec.list_map (hBn.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hU' := Primrec.ite (Primrec.eq.comp hUm (Primrec.const [])) hBn
    (Primrec.list_append.comp (Primrec.list_append.comp hUm hBn) hcross)
  exact (((heT'.pair hec').pair (hR'.pair hM')).pair (hU'.pair hBn))

private lemma primrec_st26Build :
    Primrec fun s3 : ℕ ↦
      let st : Stage26State := ofNat Stage26State s3.unpair.1.unpair.1.unpair.1
      let p : ℕ := s3.unpair.1.unpair.1.unpair.2
      let Btilde : List ℕ := ofNat (List ℕ) p.unpair.1
      let Mtilde : ℕ := p.unpair.2
      let Bnext : List ℕ := ofNat (List ℕ) s3.unpair.1.unpair.2
      let tLast : ℕ := s3.unpair.2
      encode (st26Combine ((st, (Btilde, Mtilde)), (Bnext, tLast))) := by
  have hs2 : Primrec fun s3 : ℕ ↦ s3.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hs1 : Primrec fun s3 : ℕ ↦ s3.unpair.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hs2)
  have hst : Primrec fun s3 : ℕ ↦ ofNat Stage26State s3.unpair.1.unpair.1.unpair.1 :=
    (Primrec.ofNat Stage26State).comp (Primrec.fst.comp (Primrec.unpair.comp hs1))
  have hp : Primrec fun s3 : ℕ ↦ s3.unpair.1.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hs1)
  have hBt : Primrec fun s3 : ℕ ↦ ofNat (List ℕ) s3.unpair.1.unpair.1.unpair.2.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp (Primrec.unpair.comp hp))
  have hMt : Primrec fun s3 : ℕ ↦ s3.unpair.1.unpair.1.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hp)
  have hBn : Primrec fun s3 : ℕ ↦ ofNat (List ℕ) s3.unpair.1.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hs2))
  have htLast : Primrec fun s3 : ℕ ↦ s3.unpair.2 := Primrec.snd.comp Primrec.unpair
  exact Primrec.encode.comp (primrec_st26Combine.comp ((hst.pair (hBt.pair hMt)).pair
    (hBn.pair htLast)))

/-- Oracle-independent `O.jump.jump`-program advancing one stage of Towsner's Lemma 2.6. -/
noncomputable def stage26StepCode : Code :=
  let s1 := Code.pair idCode (Code.comp Code.universal (primCode primrec_st26Call1))
  let s2 := Code.comp (Code.pair idCode (Code.comp mapEvalCode (primCode primrec_st26Call2))) s1
  let s3 := Code.comp (Code.pair idCode (Code.comp Code.universal (primCode primrec_st26Call3))) s2
  Code.comp (primCode primrec_st26Build) s3

/-- `O.jump.jump`-program computing stage `m` of Towsner's Lemma 2.6 on input `Nat.pair 0 m`. -/
noncomputable def stage26Code (ec₀ : Code) (R : ℕ) : Code :=
  Code.prec (constCode (encode (stage26Init ec₀ R)))
    (Code.comp stage26StepCode (Code.comp Code.right Code.right))

theorem primrec₂_stage26Code : Primrec₂ stage26Code := by
  have hinit : Primrec fun p : Code × ℕ ↦ encode (stage26Init p.1 p.2) :=
    Primrec.encode.comp <|
      Primrec.pair
        (Primrec.pair (Primrec.pair (Primrec.const twoPowSeqCode) Primrec.fst)
          (Primrec.pair Primrec.snd (Primrec.const 0)))
        (Primrec.const ([], []))
  exact Code.primrec₂_prec.comp (primrec_constCode.comp hinit)
    (Primrec.const (Code.comp stage26StepCode (Code.comp Code.right Code.right)))

private lemma eval_stage26StepCode {O : Set ℕ} {st : Stage26State} {T c : ℕ → ℕ}
    (hT : ∀ k, Code.eval O.oracle st.1.1.1 k = Part.some (T k))
    (hc : ∀ x, Code.eval O.oracle st.1.1.2 x = Part.some (c x))
    (hR : 0 < st.1.2.1) (hbd : ∀ x > 0, c x < st.1.2.1) :
    ∃ (Btilde : List ℕ) (Mtilde : ℕ),
      ValidFinSet Btilde Mtilde ∧ NotCase1 c Btilde Mtilde ∧
      let eg := halfMatchSeqCode st.1.1.2 Btilde Mtilde
      let Bnext := Btilde.map (evalMask T)
      let U' := if st.2.1 = [] then Bnext
        else st.2.1 ++ Bnext ++ (st.2.1.flatMap fun u ↦ Bnext.map (u + ·))
      let st' : Stage26State :=
        (((compBlockSeqCode st.1.1.1 eg, enrichHalfMatchCode st.1.1.2 eg Btilde st.1.2.1),
          (Btilde.length * st.1.2.1, Nat.log 2 (T (Mtilde - 1)) + 1)), (U', Bnext))
      Code.eval O.jump.jump.oracle stage26StepCode (encode st) = Part.some (encode st') := by
  obtain ⟨Btilde, Mtilde, hl25, hV, hNC⟩ := eval_lemma25SearchCode hR hc hbd
  refine ⟨Btilde, Mtilde, hV, hNC, ?_⟩
  let p := Nat.pair (encode Btilde) Mtilde
  let Bnext := Btilde.map (evalMask T)
  have hs1_eval : Code.eval O.jump.jump.oracle
      (Code.pair idCode (Code.comp Code.universal (primCode primrec_st26Call1))) (encode st) =
      Part.some (Nat.pair (encode st) p) := by
    rw [Code.eval_pair, eval_idCode, Code.eval_comp, eval_primCode, pfun_bind_some, ofNat_encode,
      eval_universal_set, ofNat_encode, hl25]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some, p]
  have hs2_eval : Code.eval O.jump.jump.oracle
      (Code.pair idCode (Code.comp mapEvalCode (primCode primrec_st26Call2)))
      (Nat.pair (encode st) p) =
      Part.some (Nat.pair (Nat.pair (encode st) p) (encode Bnext)) := by
    rw [Code.eval_pair, eval_idCode, Code.eval_comp, eval_primCode, pfun_bind_some]
    simp only [Nat.unpair_pair, ofNat_encode, p]
    have hme : Code.eval O.jump.jump.oracle mapEvalCode
        (Nat.pair (encode (liftCode (liftCode (evalMaskCode st.1.1.1)))) (encode Btilde)) =
        Part.some (encode Bnext) :=
      eval_mapEvalCode fun u _ ↦ by
        rw [eval_liftCode, eval_liftCode, eval_evalMaskCode hT]
    rw [hme]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
  have hs3_eval : Code.eval O.jump.jump.oracle
      (Code.pair idCode (Code.comp Code.universal (primCode primrec_st26Call3)))
      (Nat.pair (Nat.pair (encode st) p) (encode Bnext)) =
      Part.some (Nat.pair (Nat.pair (Nat.pair (encode st) p) (encode Bnext))
        (T (Mtilde - 1))) := by
    rw [Code.eval_pair, eval_idCode, Code.eval_comp, eval_primCode, pfun_bind_some]
    simp only [Nat.unpair_pair, ofNat_encode, p]
    rw [eval_universal_set, ofNat_encode, eval_liftCode, eval_liftCode, hT]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
  rw [stage26StepCode, Code.eval_comp, Code.eval_comp, Code.eval_comp, hs1_eval, pfun_bind_some,
    hs2_eval, pfun_bind_some, hs3_eval, pfun_bind_some, eval_primCode]
  simp only [Nat.unpair_pair, ofNat_encode, st26Combine, p, Bnext]

/-! ### 3. Full-matching test and avoidance tree programs for Lemma 2.6 -/

private lemma primrec_fmAtCall1 :
    Primrec fun q : ℕ ↦
      Nat.pair (encode (evalMaskCode (ofNat Code q.unpair.1.unpair.1))) q.unpair.2 :=
  Primrec₂.natPair.comp
    (Primrec.encode.comp (primrec_evalMaskCode.comp
      ((Primrec.ofNat Code).comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))))
    (Primrec.snd.comp Primrec.unpair)

private lemma primrec_fmAtQueries :
    Primrec fun p : ℕ ↦
      let U : List ℕ := ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2
      let x : ℕ := p.unpair.2
      encode (x :: (U ++ U.map (· + x))) := by
  have hU : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp <| Primrec.snd.comp <|
      Primrec.unpair.comp <| Primrec.fst.comp <|
        Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair
  have hx : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hmap : Primrec fun p : ℕ ↦
      (ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2).map (· + p.unpair.2) :=
    Primrec.list_map hU (Primrec.nat_add.comp Primrec.snd (hx.comp Primrec.fst)).to₂
  exact Primrec.encode.comp (Primrec.list_cons.comp hx (Primrec.list_append.comp hU hmap))

private lemma primrec_fmAtComb :
    Primrec fun r : ℕ ↦
      let e : ℕ := r.unpair.1.unpair.1.unpair.2
      let U : List ℕ := ofNat (List ℕ) r.unpair.1.unpair.1.unpair.1.unpair.2
      let ys : List ℕ := ofNat (List ℕ) r.unpair.2
      let c0 : ℕ := ys.getD 0 0
      let cU : List ℕ := ys.tail.take U.length
      let cUx : List ℕ := ys.tail.drop U.length
      if decide (e = 0) ||
          (List.range U.length).any (fun i ↦ cU.getD i 0 == c0 && cUx.getD i 0 == c0) then 1
      else 0 := by
  have hp : Primrec fun r : ℕ ↦ r.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hq : Primrec fun r : ℕ ↦ r.unpair.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hp)
  have he : Primrec fun r : ℕ ↦ r.unpair.1.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hU : Primrec fun r : ℕ ↦ ofNat (List ℕ) r.unpair.1.unpair.1.unpair.1.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.unpair.comp hq))))
  have hys : Primrec fun r : ℕ ↦ ofNat (List ℕ) r.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hlen := Primrec.list_length.comp hU
  have hc0 := (Primrec.list_getD 0).comp hys (Primrec.const 0)
  have hcU := Primrec.list_take.comp hlen (Primrec.list_tail.comp hys)
  have hcUx := Primrec.list_drop.comp hlen (Primrec.list_tail.comp hys)
  have htest : Primrec₂ fun (r : ℕ) (i : ℕ) ↦
      ((ofNat (List ℕ) r.unpair.2).tail.take
        (ofNat (List ℕ) r.unpair.1.unpair.1.unpair.1.unpair.2).length).getD i 0 ==
        (ofNat (List ℕ) r.unpair.2).getD 0 0 &&
      ((ofNat (List ℕ) r.unpair.2).tail.drop
        (ofNat (List ℕ) r.unpair.1.unpair.1.unpair.1.unpair.2).length).getD i 0 ==
        (ofNat (List ℕ) r.unpair.2).getD 0 0 :=
    Primrec.and.comp
      (Primrec.beq.comp ((Primrec.list_getD 0).comp (hcU.comp Primrec.fst) Primrec.snd)
        (hc0.comp Primrec.fst))
      (Primrec.beq.comp ((Primrec.list_getD 0).comp (hcUx.comp Primrec.fst) Primrec.snd)
        (hc0.comp Primrec.fst))
  have hany := Primrec.list_any (Primrec.list_range.comp hlen) htest
  have hcond := Primrec.or.comp
    ((PrimrecRel.decide (R := (· = ·)) Primrec.eq).comp he (Primrec.const 0)) hany
  exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

private noncomputable def fullMatchAtCode (ec₀ : Code) : Code :=
  Code.comp
    (queryBatchCode (primCode primrec_fmAtQueries) (primCode primrec_fmAtComb) ec₀)
    (Code.pair idCode (Code.comp Code.universal (primCode primrec_fmAtCall1)))

private lemma primrec_fullMatchAtCode : Primrec fullMatchAtCode :=
  Code.primrec₂_comp.comp
    (primrec_queryBatchCode.comp
      (Primrec.pair (Primrec.const (primCode primrec_fmAtQueries, primCode primrec_fmAtComb))
        Primrec.id))
    (Primrec.const (Code.pair idCode (Code.comp Code.universal (primCode primrec_fmAtCall1))))

private lemma eval_fullMatchAtCode {O : Set ℕ} {ec₀ eT : Code} {c₀ T : ℕ → ℕ}
    (hc : ∀ x, Code.eval O.oracle ec₀ x = Part.some (c₀ x))
    (hT : ∀ k, Code.eval O.oracle eT k = Part.some (T k))
    (U : List ℕ) (e : ℕ) :
    let _ := Classical.propDecidable
    Code.eval O.oracle (fullMatchAtCode ec₀) (Nat.pair (Nat.pair (encode eT) (encode U)) e) =
      Part.some (if 0 < e → FullMatches c₀ U (evalMask T e) then 1 else 0) := by
  classical
  let x := evalMask T e
  rw [fullMatchAtCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_comp, eval_primCode,
    pfun_bind_some]
  simp only [Nat.unpair_pair, ofNat_encode]
  rw [eval_universal_set, ofNat_encode, eval_evalMaskCode hT]
  simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
  rw [pfun_bind_some]
  refine eval_queryBatchCode (q := x :: (U ++ U.map (· + x))) (f := c₀) ?_ (fun u _ ↦ hc u) ?_
  · rw [eval_primCode]
    simp only [Nat.unpair_pair, ofNat_encode, x]
  · rw [eval_primCode]
    simp only [Nat.unpair_pair, ofNat_encode, List.map_cons, List.map_append, List.map_map,
      List.getD_cons_zero, List.tail_cons, Function.comp_def]
    have hlen : (U.map c₀).length = U.length := List.length_map _
    have htake : (U.map c₀ ++ U.map fun u ↦ c₀ (u + x)).take U.length = U.map c₀ :=
      List.take_left' hlen
    have hdrop : (U.map c₀ ++ U.map fun u ↦ c₀ (u + x)).drop U.length =
        U.map fun u ↦ c₀ (u + x) := List.drop_left' hlen
    rw [htake, hdrop]
    have hiff : (decide (e = 0) || (List.range U.length).any fun i ↦
        (U.map c₀).getD i 0 == c₀ x && (U.map fun u ↦ c₀ (u + x)).getD i 0 == c₀ x) = true ↔
        (0 < e → FullMatches c₀ U x) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (rfl | ⟨i, hi, h1, h2⟩) hepos
        · omega
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some] at h1 h2
          exact ⟨U[i], List.getElem_mem hi, h1.symm, h2.symm⟩
      · intro h
        rcases Nat.eq_zero_or_pos e with rfl | hepos
        · exact Or.inl rfl
        · right
          obtain ⟨u, hu, hc1, hc2⟩ := h hepos
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
          refine ⟨i, hi, ?_, ?_⟩
          · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, hc1]
          · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, hc2]
    by_cases hcond : (0 < e → FullMatches c₀ U (evalMask T e))
    · rw [hiff.mpr hcond]
      split_ifs <;> first | rfl | contradiction
    · have hf : (decide (e = 0) || (List.range U.length).any fun i ↦
          (U.map c₀).getD i 0 == c₀ x &&
            (U.map fun u ↦ c₀ (u + x)).getD i 0 == c₀ x) = false :=
        Bool.eq_false_iff.mpr (mt hiff.mp hcond)
      rw [hf]
      split_ifs <;> first | rfl | contradiction

private lemma primrec_st26ToPairEU :
    Primrec fun s : ℕ ↦
      let st : Stage26State := ofNat Stage26State s
      Nat.pair (encode st.1.1.1) (encode st.2.1) :=
  Primrec₂.natPair.comp
    (Primrec.encode.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.ofNat Stage26State)))))
    (Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.ofNat Stage26State))))

/-- `O.jump.jump`-program testing on `Nat.pair 0 m` whether stage `m + 1` of `stage26Code ec₀ R`
achieves full-matching (`∀ e > 0, FullMatches c₀ U_{m+1} (evalMask T_{m+1} e)`). -/
noncomputable def stageFullMatchCode (ec₀ : Code) (R : ℕ) : Code :=
  Code.comp (liftCode (decideForallCode (fullMatchAtCode ec₀)))
    (Code.comp (primCode primrec_st26ToPairEU)
      (Code.comp (stage26Code ec₀ R) (Code.pair Code.zero (Code.comp Code.succ Code.right))))

theorem primrec₂_stageFullMatchCode : Primrec₂ stageFullMatchCode :=
  Code.primrec₂_comp.comp
    (primrec_liftCode.comp (primrec_decideForallCode.comp
      (primrec_fullMatchAtCode.comp Primrec.fst)))
    (Code.primrec₂_comp.comp (Primrec.const (primCode primrec_st26ToPairEU))
      (Code.primrec₂_comp.comp primrec₂_stage26Code
        (Primrec.const (Code.pair Code.zero (Code.comp Code.succ Code.right)))))

/-- `O.jump.jump.jump`-program deciding on `0` whether some stage `m + 1` of Towsner's Lemma 2.6
achieves full-matching (Branch B = `1`, Branch A = `0`). -/
noncomputable def lemma26HasFullMatchCode (ec₀ : Code) (R : ℕ) : Code :=
  decideExistsCode (stageFullMatchCode ec₀ R)

theorem primrec₂_lemma26HasFullMatchCode : Primrec₂ lemma26HasFullMatchCode :=
  primrec_decideExistsCode.comp primrec₂_stageFullMatchCode

/-- `O.jump.jump`-program finding on `0` the least `m` such that stage `m + 1` achieves
full-matching (Branch B). -/
noncomputable def lemma26FindStageCode (ec₀ : Code) (R : ℕ) : Code :=
  findTrueCode (stageFullMatchCode ec₀ R)

theorem primrec₂_lemma26FindStageCode : Primrec₂ lemma26FindStageCode :=
  primrec_findTrueCode.comp primrec₂_stageFullMatchCode

private lemma primrec_st26ToB :
    Primrec fun s : ℕ ↦ encode (ofNat Stage26State s).2.2 :=
  Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.ofNat Stage26State)))

/-- `O.jump.jump`-program returning `encode B_{n+1}` on input `n` (level bounds for Branch A). -/
noncomputable def bounds26Code (ec₀ : Code) (R : ℕ) : Code :=
  Code.comp (primCode primrec_st26ToB)
    (Code.comp (stage26Code ec₀ R) (Code.pair Code.zero Code.succ))

theorem primrec₂_bounds26Code : Primrec₂ bounds26Code :=
  Code.primrec₂_comp.comp (Primrec.const (primCode primrec_st26ToB))
    (Code.primrec₂_comp.comp primrec₂_stage26Code
      (Primrec.const (Code.pair Code.zero Code.succ)))

private lemma primrec_rangeLenOfNat :
    Primrec fun s : ℕ ↦ encode (List.range (ofNat (List ℕ) s).length) :=
  Primrec.encode.comp (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.ofNat (List ℕ))))

private lemma primrec_checkBoundsMem :
    Primrec fun p : ℕ ↦
      let σ : List ℕ := ofNat (List ℕ) p.unpair.1
      let bs : List (List ℕ) := (ofNat (List ℕ) p.unpair.2).map (ofNat (List ℕ))
      if (List.range σ.length).all fun j ↦ (bs.getD j []).contains (σ.getD j 0) then 1 else 0 := by
  have hσ : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair)
  have hbs : Primrec fun p : ℕ ↦ (ofNat (List ℕ) p.unpair.2).map (ofNat (List ℕ)) :=
    Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))
      ((Primrec.ofNat (List ℕ)).comp Primrec.snd).to₂
  have hmem : Primrec₂ fun (p : ℕ) (j : ℕ) ↦
      (((ofNat (List ℕ) p.unpair.2).map (ofNat (List ℕ))).getD j []).contains
        ((ofNat (List ℕ) p.unpair.1).getD j 0) := by
    have hL : Primrec fun q : ℕ × ℕ ↦
        ((ofNat (List ℕ) q.1.unpair.2).map (ofNat (List ℕ))).getD q.2 [] :=
      (Primrec.list_getD []).comp (hbs.comp Primrec.fst) Primrec.snd
    have hx : Primrec fun q : ℕ × ℕ ↦ (ofNat (List ℕ) q.1.unpair.1).getD q.2 0 :=
      (Primrec.list_getD 0).comp (hσ.comp Primrec.fst) Primrec.snd
    exact (Primrec.list_any hL (Primrec.beq.comp Primrec.snd (hx.comp Primrec.fst)).to₂).of_eq
      fun q ↦ by
        apply Bool.eq_iff_iff.mpr
        simp [beq_iff_eq]
  have hall := Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hσ)) hmem
  exact Primrec.ite (Primrec.eq.comp hall (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

private lemma primrec_blockNUOfNat :
    Primrec fun s : ℕ ↦ encode (blockNU (ofNat (List ℕ) s)) :=
  Primrec.encode.comp (primrec_blockNU.comp (Primrec.ofNat (List ℕ)))

private lemma primrec_avoidColorComb :
    Primrec fun p : ℕ ↦
      let q : ℕ := p.unpair.1.unpair.1
      let ys : List ℕ := ofNat (List ℕ) p.unpair.2
      if ys.all (fun y ↦ !(y == q)) then 1 else 0 := by
  have hq : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hys : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hall := Primrec.list_all hys
    (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hq.comp Primrec.fst))).to₂
  exact Primrec.ite (Primrec.eq.comp hall (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

private lemma primrec_mulPair : Primrec fun p : ℕ ↦ p.unpair.1 * p.unpair.2 :=
  Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

/-- `O.jump.jump`-program deciding membership of `σ` in the Branch-A avoidance tree `K_q`:
`∀ j < σ.length, σ[j] ∈ B_{j+1}` and `∀ u ∈ blockNU σ, c₀ u ≠ q`. -/
noncomputable def avoidTree26Code (ec₀ : Code) (R q : ℕ) : Code :=
  let cBounds := queryBatchCode (primCode primrec_rangeLenOfNat)
    (primCode primrec_checkBoundsMem) (bounds26Code ec₀ R)
  let cAvoid := Code.comp
    (queryBatchCode (Code.comp (primCode primrec_blockNUOfNat) Code.right)
      (primCode primrec_avoidColorComb) (liftCode (liftCode ec₀)))
    (Code.pair (constCode q) idCode)
  Code.comp (primCode primrec_mulPair) (Code.pair cBounds cAvoid)

theorem primrec_avoidTree26Code :
    Primrec fun p : (Code × ℕ) × ℕ ↦ avoidTree26Code p.1.1 p.1.2 p.2 := by
  have hec : Primrec fun p : (Code × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hR : Primrec fun p : (Code × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hq : Primrec fun p : (Code × ℕ) × ℕ ↦ p.2 := Primrec.snd
  have hcB := primrec_queryBatchCode.comp
    (Primrec.pair (Primrec.const (primCode primrec_rangeLenOfNat, primCode primrec_checkBoundsMem))
      (primrec₂_bounds26Code.comp hec hR))
  have hcA := Code.primrec₂_comp.comp
    (primrec_queryBatchCode.comp
      (Primrec.pair
        (Primrec.const (Code.comp (primCode primrec_blockNUOfNat) Code.right,
          primCode primrec_avoidColorComb))
        (primrec_liftCode.comp (primrec_liftCode.comp hec))))
    (Code.primrec₂_pair.comp (primrec_constCode.comp hq) (Primrec.const idCode))
  exact Code.primrec₂_comp.comp (Primrec.const (primCode primrec_mulPair))
    (Code.primrec₂_pair.comp hcB hcA)

/-! ### 4. Main theorem for Towsner Lemma 2.6 -/

private lemma exists_inf_fiber_of_lt {f : ℕ → ℕ} {R : ℕ} (hf : ∀ m, f m < R) :
    ∃ q < R, ∀ L : ℕ, ∃ m ≥ L, f m = q := by
  by_contra hno
  push Not at hno
  have hbd : ∀ q ∈ List.range R, ∃ L, ∀ m ≥ L, f m ≠ q := fun q hq ↦
    hno q (List.mem_range.mp hq)
  have hmax : ∀ l : List ℕ, (∀ q ∈ l, ∃ L, ∀ m ≥ L, f m ≠ q) →
      ∃ M, ∀ q ∈ l, ∀ m ≥ M, f m ≠ q := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, fun _ hq ↦ absurd hq List.not_mem_nil⟩
    | cons a rest ih =>
      intro h
      obtain ⟨La, hLa⟩ := h a List.mem_cons_self
      obtain ⟨Mr, hMr⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem a hq)
      refine ⟨max La Mr, fun q hq m hm ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact hLa m ((le_max_left _ _).trans hm)
      · exact hMr q hqr m ((le_max_right _ _).trans hm)
  obtain ⟨M, hM⟩ := hmax (List.range R) hbd
  exact hM (f M) (List.mem_range.mpr (hf M)) M le_rfl rfl

/-- **Effective Towsner Lemma 2.6**: given an `O`-program `ec₀` computing an `R`-bounded coloring
`c₀` (`0 < R`), `lemma26HasFullMatchCode ec₀ R` decides at level `O'''` between:
- **Branch B (`1`)**: `lemma26FindStageCode ec₀ R` and `stage26Code ec₀ R` (at level `O''`) extract
  a valid finite set `(U, M)` and an **`O`-program** `eT` for a block sequence `T` above `M` that
  is full-matched by `U` for `c₀`.
- **Branch A (`0`)**: some `q < R` passes `isInfNodeCode (bounds26Code ec₀ R)
  (avoidTree26Code ec₀ R q)` at `encode []` (at level `O'''`), and for EVERY `q < R` passing this
  test, `leftmostPathCode` yields an explicit **`O'''`-program** `eh` for a block sequence `h`
  whose finite sums avoid color `q`, together with `reindexPullbackCode` computing an `(R - 1)`-
  bounded coloring at level `O'''`. -/
theorem lemma26_spec {O : Set ℕ} {ec₀ : Code} {c₀ : ℕ → ℕ} {R : ℕ}
    (hR : 0 < R) (hc₀ : ∀ x, Code.eval O.oracle ec₀ x = Part.some (c₀ x))
    (hbd₀ : ∀ x > 0, c₀ x < R) :
    (∃ b : Bool,
      Code.eval O.jump.jump.jump.oracle (lemma26HasFullMatchCode ec₀ R) 0 =
        Part.some (if b then 1 else 0) ∧
      (b = true →
        ∃ (m : ℕ) (st : Stage26State) (T : ℕ → ℕ),
          Code.eval O.jump.jump.oracle (lemma26FindStageCode ec₀ R) 0 = Part.some m ∧
          Code.eval O.jump.jump.oracle (stage26Code ec₀ R) (Nat.pair 0 (m + 1)) =
            Part.some (encode st) ∧
          ValidFinSet st.2.1 st.1.2.2 ∧
          (∀ i, Code.eval O.oracle st.1.1.1 i = Part.some (T i)) ∧
          IsBlockSeq T ∧
          (∀ i, st.1.2.2 ≤ padicValNat 2 (T i)) ∧
          (∀ e > 0, FullMatches c₀ st.2.1 (evalMask T e))) ∧
      (b = false →
        (∃ q < R,
          Code.eval O.jump.jump.jump.oracle
            (isInfNodeCode (bounds26Code ec₀ R) (avoidTree26Code ec₀ R q))
            (encode ([] : List ℕ)) = Part.some 1) ∧
        (∀ q < R,
          (∃ bq : Bool,
            Code.eval O.jump.jump.jump.oracle
              (isInfNodeCode (bounds26Code ec₀ R) (avoidTree26Code ec₀ R q))
              (encode ([] : List ℕ)) = Part.some (if bq then 1 else 0)) ∧
          (Code.eval O.jump.jump.jump.oracle
              (isInfNodeCode (bounds26Code ec₀ R) (avoidTree26Code ec₀ R q))
              (encode ([] : List ℕ)) = Part.some 1 →
            let eh := leftmostPathCode (bounds26Code ec₀ R) (avoidTree26Code ec₀ R q)
            ∃ h : ℕ → ℕ,
              (∀ i, Code.eval O.jump.jump.jump.oracle eh i = Part.some (h i)) ∧
              IsBlockSeq h ∧
              (∀ e > 0, c₀ (evalMask h e) ≠ q) ∧
              (∀ e, Code.eval O.jump.jump.jump.oracle
                (reindexPullbackCode q (liftCodeIter 3 ec₀) eh) e =
                  Part.some (reindexColor q (c₀ (evalMask h e)))) ∧
              (∀ e > 0, reindexColor q (c₀ (evalMask h e)) < R - 1))))) := by
  classical
  -- Construct the full sequence of stage-26 states and their invariants by induction on `m`.
  have hstages : ∀ m : ℕ, ∃ (st : Stage26State) (T c : ℕ → ℕ),
      Code.eval O.jump.jump.oracle (stage26Code ec₀ R) (Nat.pair 0 m) = Part.some (encode st) ∧
      (∀ i, Code.eval O.oracle st.1.1.1 i = Part.some (T i)) ∧
      (∀ x, Code.eval O.oracle st.1.1.2 x = Part.some (c x)) ∧
      IsBlockSeq T ∧
      (∀ i, st.1.2.2 ≤ padicValNat 2 (T i)) ∧
      0 < st.1.2.1 ∧
      (∀ e > 0, c e < st.1.2.1) ∧
      (m = 0 → st.2.1 = []) ∧
      (0 < m → ValidFinSet st.2.1 st.1.2.2 ∧ ValidFinSet st.2.2 st.1.2.2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨stage26Init ec₀ R, fun k ↦ 2 ^ k, c₀, ?_, ?_, hc₀, isBlockSeq_two_pow,
        fun _ ↦ Nat.zero_le _, hR, hbd₀, fun _ ↦ rfl, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
      · simp [stage26Code]
      · intro i; exact eval_twoPowSeqCode O.oracle i
    | succ m ih =>
      obtain ⟨st, T, c, hst_eval, hT_eval, hc_eval, hT_blk, hT_M, hRm, hc_bd, hU0, hUpos⟩ := ih
      obtain ⟨Btilde, Mtilde, hV, hNC, hstep_eval⟩ :=
        eval_stage26StepCode hT_eval hc_eval hRm hc_bd
      obtain ⟨g, hg_eval, hg_blk, hg_M, hg_hm⟩ := eval_halfMatchSeqCode hc_eval hNC
      let eg := halfMatchSeqCode st.1.1.2 Btilde Mtilde
      let Bnext := Btilde.map (evalMask T)
      let U' := if st.2.1 = [] then Bnext
        else st.2.1 ++ Bnext ++ (st.2.1.flatMap fun u ↦ Bnext.map (u + ·))
      let M' := Nat.log 2 (T (Mtilde - 1)) + 1
      let st' : Stage26State :=
        (((compBlockSeqCode st.1.1.1 eg, enrichHalfMatchCode st.1.1.2 eg Btilde st.1.2.1),
          (Btilde.length * st.1.2.1, M')), (U', Bnext))
      obtain ⟨c', hc'_eval, hc'_spec⟩ := eval_enrichHalfMatchCode hc_eval hg_eval Btilde st.1.2.1
      have hMt_pos : 0 < Mtilde := hV.pos_bound
      have hBnext_valid : ValidFinSet Bnext M' := by
        rw [validFinSet_iff]
        refine ⟨by simpa [Bnext] using (validFinSet_iff.mp hV).1, fun x hx ↦ ?_⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hbpos, hblt⟩ := (validFinSet_iff.mp hV).2 b hb
        have hblog : Nat.log 2 b ≤ Mtilde - 1 := by
          have := (lt_two_pow_iff_log_lt hbpos).mp hblt; omega
        have hposT := evalMask_pos hT_blk hbpos
        refine ⟨hposT, (lt_two_pow_iff_log_lt hposT).mpr ?_⟩
        rw [log_evalMask hT_blk hbpos]
        have hmonoT : T (Nat.log 2 b) ≤ T (Mtilde - 1) := hT_blk.strictMono.monotone hblog
        exact Nat.lt_succ_of_le (Nat.log_mono_right hmonoT)
      have hM_le_M' : st.1.2.2 ≤ M' :=
        (hT_M (Mtilde - 1)).trans ((padicValNat_two_le_log_two (hT_blk.pos _)).trans
          (Nat.le_succ _))
      have hBnext_M : ∀ b ∈ Bnext, st.1.2.2 ≤ padicValNat 2 b := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        rw [padicValNat_evalMask hT_blk ((validFinSet_iff.mp hV).2 b hb).1]
        exact hT_M _
      have hU'_valid : ValidFinSet U' M' := by
        dsimp only [U']
        split_ifs with hu
        · exact hBnext_valid
        · have hmpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hp
            · exact absurd (hU0 rfl) hu
            · exact hp
          have hUV := validFinSet_iff.mp (hUpos hmpos).1
          have hBV' := validFinSet_iff.mp hBnext_valid
          rw [validFinSet_iff]
          refine ⟨?_, fun x hx ↦ ?_⟩
          · intro hnil
            simp only [List.append_eq_nil_iff] at hnil
            exact hUV.1 hnil.1.1
          · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hx
            rcases hx with (hx | hx) | ⟨u, huU, b, hbB, rfl⟩
            · obtain ⟨hupos, hult⟩ := hUV.2 x hx
              exact ⟨hupos, hult.trans_le (Nat.pow_le_pow_right (by decide) hM_le_M')⟩
            · exact hBV'.2 x hx
            · obtain ⟨hupos, hult⟩ := hUV.2 u huU
              obtain ⟨hbpos, hblt⟩ := hBV'.2 b hbB
              have hlt_ub : Nat.log 2 u < padicValNat 2 b :=
                ((lt_two_pow_iff_log_lt hupos).mp hult).trans_le (hBnext_M b hbB)
              have hpos_ub : 0 < u + b := Nat.add_pos_left hupos b
              refine ⟨hpos_ub, (lt_two_pow_iff_log_lt hpos_ub).mpr ?_⟩
              rw [log_add_of_log_lt hbpos hlt_ub]
              exact (lt_two_pow_iff_log_lt hbpos).mp hblt
      refine ⟨st', fun i ↦ evalMask T (g i), c', ?_, fun i ↦ eval_compBlockSeqCode hT_eval
        hg_eval i, hc'_eval, isBlockSeq_comp hT_blk hg_blk, fun i ↦ ?_,
        Nat.mul_pos (List.length_pos_of_ne_nil (validFinSet_iff.mp hV).1) hRm, fun e he ↦ ?_,
        fun h ↦ absurd h (Nat.succ_ne_zero m), fun _ ↦ ⟨hU'_valid, hBnext_valid⟩⟩
      · conv_lhs => unfold stage26Code
        rw [Code.eval_prec_succ]
        change Code.eval O.jump.jump.oracle (stage26Code ec₀ R) (Nat.pair 0 m) >>= _ = _
        rw [hst_eval, Part.bind_eq_bind, Part.bind_some, Code.eval_comp, Code.eval_comp,
          Code.eval_right, pfun_bind_some, Code.eval_right, pfun_bind_some, Nat.unpair_pair,
          Nat.unpair_pair]
        exact hstep_eval
      · rw [padicValNat_evalMask hT_blk (hg_blk.pos i)]
        have hlt_i : Mtilde - 1 < padicValNat 2 (g i) := by have := hg_M i; omega
        exact hT_blk.log_lt_padicValNat hlt_i
      · obtain ⟨-, -, -, hc'_lt, -⟩ := hc'_spec e (hc_bd _ (evalMask_pos hg_blk he)) (hg_hm e he)
        exact hc'_lt
  -- Extract canonical functions `stSeq`, `Tseq`, `cSeq` from `hstages`.
  let stSeq : ℕ → Stage26State := fun m ↦ (hstages m).choose
  let Tseq : ℕ → ℕ → ℕ := fun m ↦ (hstages m).choose_spec.choose
  let cSeq : ℕ → ℕ → ℕ := fun m ↦ (hstages m).choose_spec.choose_spec.choose
  have hst_eval : ∀ m, Code.eval O.jump.jump.oracle (stage26Code ec₀ R) (Nat.pair 0 m) =
      Part.some (encode (stSeq m)) := fun m ↦ (hstages m).choose_spec.choose_spec.choose_spec.1
  have hT_eval : ∀ m i, Code.eval O.oracle (stSeq m).1.1.1 i = Part.some (Tseq m i) :=
    fun m ↦ (hstages m).choose_spec.choose_spec.choose_spec.2.1
  have hc_eval : ∀ m x, Code.eval O.oracle (stSeq m).1.1.2 x = Part.some (cSeq m x) :=
    fun m ↦ (hstages m).choose_spec.choose_spec.choose_spec.2.2.1
  have hT_blk : ∀ m, IsBlockSeq (Tseq m) :=
    fun m ↦ (hstages m).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hT_M : ∀ m i, (stSeq m).1.2.2 ≤ padicValNat 2 (Tseq m i) :=
    fun m ↦ (hstages m).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hR_pos : ∀ m, 0 < (stSeq m).1.2.1 :=
    fun m ↦ (hstages m).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hc_bd : ∀ m e, 0 < e → cSeq m e < (stSeq m).1.2.1 :=
    fun m ↦ (hstages m).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  have hU_zero : (stSeq 0).2.1 = [] :=
    (hstages 0).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1 rfl
  have hUV : ∀ m, 0 < m → ValidFinSet (stSeq m).2.1 (stSeq m).1.2.2 :=
    fun m hm ↦ ((hstages m).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 hm).1
  have hBV : ∀ m, 0 < m → ValidFinSet (stSeq m).2.2 (stSeq m).1.2.2 :=
    fun m hm ↦ ((hstages m).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 hm).2
  -- Extract step relations between `stSeq m` and `stSeq (m + 1)`.
  have hstep_rel : ∀ m, ∃ (Btilde : List ℕ) (Mtilde : ℕ) (g : ℕ → ℕ),
      ValidFinSet Btilde Mtilde ∧
      IsBlockSeq g ∧
      (∀ i, Mtilde ≤ padicValNat 2 (g i)) ∧
      (stSeq (m + 1)).2.2 = Btilde.map (evalMask (Tseq m)) ∧
      (stSeq (m + 1)).2.1 = (if (stSeq m).2.1 = [] then (stSeq (m + 1)).2.2
        else (stSeq m).2.1 ++ (stSeq (m + 1)).2.2 ++
          ((stSeq m).2.1.flatMap fun u ↦ (stSeq (m + 1)).2.2.map (u + ·))) ∧
      (∀ i, Tseq (m + 1) i = evalMask (Tseq m) (g i)) ∧
      (∀ e > 0, ∃ (idx : ℕ) (hidx : idx < Btilde.length),
        cSeq (m + 1) e = idx * (stSeq m).1.2.1 + cSeq m (evalMask g e) ∧
        cSeq m (Btilde[idx]'hidx + evalMask g e) = cSeq m (evalMask g e)) := by
    intro m
    obtain ⟨Btilde, Mtilde, hV, hNC, hstep_eval⟩ :=
      eval_stage26StepCode (hT_eval m) (hc_eval m) (hR_pos m) (hc_bd m)
    obtain ⟨g, hg_eval, hg_blk, hg_M, hg_hm⟩ := eval_halfMatchSeqCode (hc_eval m) hNC
    obtain ⟨c', hc'_eval, hc'_spec⟩ := eval_enrichHalfMatchCode (hc_eval m) hg_eval Btilde
      (stSeq m).1.2.1
    have hst_succ_eq : Code.eval O.jump.jump.oracle (stage26Code ec₀ R) (Nat.pair 0 (m + 1)) =
        Code.eval O.jump.jump.oracle stage26StepCode (encode (stSeq m)) := by
      conv_lhs => unfold stage26Code
      rw [Code.eval_prec_succ]
      change Code.eval O.jump.jump.oracle (stage26Code ec₀ R) (Nat.pair 0 m) >>= _ = _
      rw [hst_eval m, Part.bind_eq_bind, Part.bind_some, Code.eval_comp, Code.eval_comp,
        Code.eval_right, pfun_bind_some, Code.eval_right, pfun_bind_some, Nat.unpair_pair,
        Nat.unpair_pair]
    have hst_eq : stSeq (m + 1) =
        (((compBlockSeqCode (stSeq m).1.1.1 (halfMatchSeqCode (stSeq m).1.1.2 Btilde Mtilde),
          enrichHalfMatchCode (stSeq m).1.1.2 (halfMatchSeqCode (stSeq m).1.1.2 Btilde Mtilde)
            Btilde (stSeq m).1.2.1),
          (Btilde.length * (stSeq m).1.2.1, Nat.log 2 (Tseq m (Mtilde - 1)) + 1)),
          (if (stSeq m).2.1 = [] then Btilde.map (evalMask (Tseq m))
            else (stSeq m).2.1 ++ Btilde.map (evalMask (Tseq m)) ++
              ((stSeq m).2.1.flatMap fun u ↦ (Btilde.map (evalMask (Tseq m))).map (u + ·)),
            Btilde.map (evalMask (Tseq m)))) := by
      have h1 := hst_eval (m + 1)
      rw [hst_succ_eq, hstep_eval, Part.some_inj, encode_inj] at h1
      exact h1.symm
    refine ⟨Btilde, Mtilde, g, hV, hg_blk, hg_M, ?_, ?_, fun i ↦ ?_, fun e he ↦ ?_⟩
    · rw [hst_eq]
    · rw [hst_eq]
    · have h1 := hT_eval (m + 1) i
      rw [hst_eq] at h1
      have h2 := eval_compBlockSeqCode (hT_eval m) hg_eval i
      exact Part.some_inj.mp (h1.symm.trans h2)
    · have hc1 : cSeq (m + 1) e = c' e := by
        have h1 := hc_eval (m + 1) e
        rw [hst_eq] at h1
        exact Part.some_inj.mp (h1.symm.trans (hc'_eval e))
      obtain ⟨idx, hidx, heq, -, hhm⟩ :=
        hc'_spec e (hc_bd m _ (evalMask_pos hg_blk he)) (hg_hm e he)
      exact ⟨idx, hidx, hc1.trans heq, hhm⟩
  -- Key base identities at `m = 0`.
  have hst0_eq : stSeq 0 = stage26Init ec₀ R := by
    have h1 := hst_eval 0
    simp only [stage26Code, Code.eval_prec_zero, eval_constCode, Part.some_inj, encode_inj] at h1
    exact h1.symm
  have hT0_eq : ∀ i, Tseq 0 i = 2 ^ i := fun i ↦ by
    have h1 := hT_eval 0 i; rw [hst0_eq] at h1
    exact Part.some_inj.mp (h1.symm.trans (eval_twoPowSeqCode O.oracle i))
  have hc0_eq : ∀ x, cSeq 0 x = c₀ x := fun x ↦ by
    have h1 := hc_eval 0 x; rw [hst0_eq] at h1
    exact Part.some_inj.mp (h1.symm.trans (hc₀ x))
  -- Every `b ∈ B (m + 1)` has `padicValNat 2 b ≥ M m`.
  have hB_ge_M : ∀ m, ∀ b ∈ (stSeq (m + 1)).2.2, (stSeq m).1.2.2 ≤ padicValNat 2 b := by
    intro m b hb
    obtain ⟨Btilde, Mtilde, -, hV, -, -, hBnext, -, -, -⟩ := hstep_rel m
    rw [hBnext] at hb
    obtain ⟨bt, hbt, rfl⟩ := List.mem_map.mp hb
    rw [padicValNat_evalMask (hT_blk m) ((validFinSet_iff.mp hV).2 bt hbt).1]
    exact hT_M m _
  -- Every nonempty sum from `bs` with `bs[i] ∈ B (i + 1)` lies in `U m`.
  have hblockNU_sub_U : ∀ m (bs : List ℕ) (hlen : bs.length = m),
      (∀ i (hi : i < m), bs[i]'(hlen ▸ hi) ∈ (stSeq (i + 1)).2.2) →
      ∀ u ∈ blockNU bs, u ∈ (stSeq m).2.1 := by
    intro m
    induction m with
    | zero =>
      intro bs hlen _ u hu
      rw [List.eq_nil_of_length_eq_zero hlen] at hu
      obtain ⟨e, he, hlt, -⟩ := mem_blockNU_iff.mp hu
      simp at hlt; omega
    | succ m ih =>
      intro bs hlen hmem u hu
      have hne : bs ≠ [] := List.ne_nil_of_length_eq_add_one hlen
      let pre := bs.dropLast
      let last := bs.getLast hne
      have hsplit : bs = pre ++ [last] := (List.dropLast_append_getLast hne).symm
      have hpre_len : pre.length = m := by simp [pre, hlen]
      have hpre_mem : ∀ i (hi : i < m), pre[i]'(by omega) ∈ (stSeq (i + 1)).2.2 := fun i hi ↦ by
        have h1 := hmem i (Nat.lt_succ_of_lt hi)
        have heq : pre[i]'(by omega) = bs[i]'(by omega) := by
          simp [pre, List.getElem_dropLast]
        rwa [heq]
      have hlast_mem : last ∈ (stSeq (m + 1)).2.2 := by
        have h1 := hmem m (Nat.lt_succ_self m)
        have heq : last = bs[m]'(by omega) := by
          simp [last, List.getLast_eq_getElem, hlen]
        rwa [heq]
      obtain ⟨-, -, -, -, -, -, -, hUsucc, -, -⟩ := hstep_rel m
      rw [hsplit, mem_blockNU_append_singleton_iff] at hu
      rw [hUsucc]
      rcases hu with huPre | rfl | ⟨d, hdPre, rfl⟩
      · have hdU := ih pre hpre_len hpre_mem u huPre
        split_ifs with hnil
        · rw [hnil] at hdU; exact absurd hdU List.not_mem_nil
        · simp [hdU]
      · split_ifs <;> simp [hlast_mem]
      · have hdU := ih pre hpre_len hpre_mem d hdPre
        split_ifs with hnil
        · rw [hnil] at hdU; exact absurd hdU List.not_mem_nil
        · simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨d, hdU, last, hlast_mem, rfl⟩
  -- Telescoping Half-Matching Claim: for every `m` and every `v` achieved by `cSeq m`,
  -- there exist `col0` and `bs` (`bs[i] ∈ B (i + 1)`) such that for all `a > 0` with
  -- `cSeq m a = v`, `c₀ (evalMask (Tseq m) a) = col0` and
  -- `∀ u ∈ blockNU bs, c₀ (u + evalMask (Tseq m) a) = col0`.
  have htel : ∀ m v, (∃ a > 0, cSeq m a = v) →
      ∃ (col0 : ℕ) (bs : List ℕ) (hlen : bs.length = m),
        (∀ i (hi : i < m), bs[i]'(hlen ▸ hi) ∈ (stSeq (i + 1)).2.2) ∧
        ∀ a > 0, cSeq m a = v →
          c₀ (evalMask (Tseq m) a) = col0 ∧
          ∀ u ∈ blockNU bs, c₀ (u + evalMask (Tseq m) a) = col0 := by
    intro m
    induction m with
    | zero =>
      intro v ⟨a₀, ha₀, hca₀⟩
      refine ⟨v, [], rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun a _ hca ↦ ?_⟩
      have hTa : evalMask (Tseq 0) a = a := by
        have hfun : Tseq 0 = fun k ↦ 2 ^ k := funext hT0_eq
        rw [hfun, evalMask_two_pow_seq]
      refine ⟨by rw [hTa, ← hc0_eq, hca], fun u hu ↦ ?_⟩
      obtain ⟨e, he, hlt, -⟩ := mem_blockNU_iff.mp hu
      simp at hlt; omega
    | succ m ih =>
      intro v ⟨a₀, ha₀, hca₀⟩
      obtain ⟨Btilde, Mtilde, g, hV, hg_blk, hg_M, hBnext, -, hTsucc, hcsucc⟩ := hstep_rel m
      obtain ⟨idx₀, hidx₀, hca₀_eq, -⟩ := hcsucc a₀ ha₀
      let v' := cSeq m (evalMask g a₀)
      have hv'_ex : ∃ x > 0, cSeq m x = v' := ⟨evalMask g a₀, evalMask_pos hg_blk ha₀, rfl⟩
      obtain ⟨col0, bs, hbs_len, hbs_mem, hbs_prop⟩ := ih v' hv'_ex
      let bt := Btilde[idx₀]'hidx₀
      let b := evalMask (Tseq m) bt
      have hb_mem : b ∈ (stSeq (m + 1)).2.2 := by
        rw [hBnext]; exact List.mem_map.mpr ⟨bt, List.getElem_mem hidx₀, rfl⟩
      refine ⟨col0, bs ++ [b], by simp [hbs_len], fun i hi ↦ ?_, fun a ha hca ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · simpa [List.getElem_append_left (by omega : i < bs.length)] using hbs_mem i hlt
        · subst hEq
          have hget : (bs ++ [b])[i]'(by simp [hbs_len]) = b := by
            rw [List.getElem_append_right (by omega)]; simp [hbs_len]
          rwa [hget]
      · obtain ⟨idx, hidx, hca_eq, hhm⟩ := hcsucc a ha
        have hsame : idx * (stSeq m).1.2.1 + cSeq m (evalMask g a) =
            idx₀ * (stSeq m).1.2.1 + v' := by
          rw [← hca_eq, hca, ← hca₀, hca₀_eq]
        have hlt1 : cSeq m (evalMask g a) < (stSeq m).1.2.1 :=
          hc_bd m _ (evalMask_pos hg_blk ha)
        have hlt2 : v' < (stSeq m).1.2.1 := hc_bd m _ (evalMask_pos hg_blk ha₀)
        have hmod : cSeq m (evalMask g a) = v' := by
          have h1 := congrArg (· % (stSeq m).1.2.1) hsame
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt1,
            Nat.mod_eq_of_lt hlt2] at h1
          exact h1
        have hidx_eq : idx = idx₀ := by
          have hmul : idx * (stSeq m).1.2.1 = idx₀ * (stSeq m).1.2.1 := by omega
          exact Nat.eq_of_mul_eq_mul_right (hR_pos m) hmul
        subst hidx_eq
        have hx1_pos : 0 < evalMask g a := evalMask_pos hg_blk ha
        have hbt_pos : 0 < bt := ((validFinSet_iff.mp hV).2 bt (List.getElem_mem hidx)).1
        have hbt_lt : bt < 2 ^ Mtilde := ((validFinSet_iff.mp hV).2 bt (List.getElem_mem hidx)).2
        have hlt_bt_x1 : Nat.log 2 bt < padicValNat 2 (evalMask g a) := by
          rw [padicValNat_evalMask hg_blk ha]
          exact ((lt_two_pow_iff_log_lt hbt_pos).mp hbt_lt).trans_le (hg_M _)
        have hT_comp : evalMask (Tseq (m + 1)) a = evalMask (Tseq m) (evalMask g a) := by
          have hfun : Tseq (m + 1) = fun i ↦ evalMask (Tseq m) (g i) := funext hTsucc
          rw [hfun, evalMask_comp hg_blk]
        have hT_add : evalMask (Tseq m) (bt + evalMask g a) = b + evalMask (Tseq (m + 1)) a := by
          rw [evalMask_add (Tseq m) hx1_pos hlt_bt_x1, hT_comp]
        have hp1 := hbs_prop (evalMask g a) hx1_pos hmod
        have hp2 := hbs_prop (bt + evalMask g a) (Nat.add_pos_left hbt_pos _) (hhm.trans hmod)
        refine ⟨by rw [hT_comp]; exact hp1.1, fun u hu ↦ ?_⟩
        rw [mem_blockNU_append_singleton_iff] at hu
        rcases hu with huPre | rfl | ⟨d, hdPre, rfl⟩
        · rw [hT_comp]; exact hp1.2 u huPre
        · rw [← hT_add]; exact hp2.1
        · rw [add_assoc, ← hT_add]; exact hp2.2 d hdPre
  -- Evaluate `stageFullMatchCode ec₀ R` at `Nat.pair 0 m` relative to `O.jump.jump`.
  let StageFM : ℕ → Prop := fun m ↦
    ∀ e > 0, FullMatches c₀ (stSeq (m + 1)).2.1 (evalMask (Tseq (m + 1)) e)
  have hstageFM_eval : ∀ m,
      Code.eval O.jump.jump.oracle (stageFullMatchCode ec₀ R) (Nat.pair 0 m) =
        Part.some (if StageFM m then 1 else 0) := by
    intro m
    rw [stageFullMatchCode, Code.eval_comp, Code.eval_comp, Code.eval_comp, Code.eval_pair,
      Code.eval_zero, Code.eval_comp, Code.eval_right, pfun_bind_some, Nat.unpair_pair,
      Code.eval_succ]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, hst_eval (m + 1), pfun_bind_some, eval_primCode, pfun_bind_some,
      ofNat_encode, eval_liftCode]
    exact @eval_decideForallCode O (fullMatchAtCode ec₀)
      (Nat.pair (encode (stSeq (m + 1)).1.1.1) (encode (stSeq (m + 1)).2.1))
      (fun e ↦ 0 < e → FullMatches c₀ (stSeq (m + 1)).2.1 (evalMask (Tseq (m + 1)) e))
      (fun _ ↦ Classical.propDecidable _)
      (fun e ↦ eval_fullMatchAtCode hc₀ (hT_eval (m + 1)) (stSeq (m + 1)).2.1 e)
  -- Evaluate `lemma26HasFullMatchCode ec₀ R` at `0` relative to `O.jump.jump.jump`.
  have hhasFM_eval : Code.eval O.jump.jump.jump.oracle (lemma26HasFullMatchCode ec₀ R) 0 =
      Part.some (if ∃ m, StageFM m then 1 else 0) :=
    @eval_decideExistsCode O.jump.jump (stageFullMatchCode ec₀ R) 0 StageFM
      (fun _ ↦ Classical.propDecidable _) hstageFM_eval
  refine ⟨decide (∃ m, StageFM m), ?_, fun htrue ↦ ?_, fun hfalse ↦ ?_⟩
  · rw [hhasFM_eval]
    exact congrArg Part.some (if_congr (by simp) rfl rfl)
  · have hex : ∃ m, StageFM m := of_decide_eq_true htrue
    have hfind := @eval_findTrueCode O.jump.jump.oracle (stageFullMatchCode ec₀ R) 0 StageFM
      (fun _ ↦ Classical.propDecidable _) hstageFM_eval hex
    let m := Nat.find hex
    exact ⟨m, stSeq (m + 1), Tseq (m + 1), hfind, hst_eval (m + 1), hUV (m + 1) (Nat.succ_pos m),
      hT_eval (m + 1), hT_blk (m + 1), hT_M (m + 1), Nat.find_spec hex⟩
  · have hnoFM : ∀ m, ¬ StageFM m := fun m hm ↦ (of_decide_eq_false hfalse) ⟨m, hm⟩
    -- Analyze `bounds26Code` and `avoidTree26Code` for every `q : ℕ`.
    let bounds : ℕ → List ℕ := fun n ↦ (stSeq (n + 1)).2.2
    have hB_eval : ∀ n, Code.eval O.jump.jump.oracle (bounds26Code ec₀ R) n =
        Part.some (encode (bounds n)) := by
      intro n
      rw [bounds26Code, Code.eval_comp, Code.eval_comp, Code.eval_pair, Code.eval_zero,
        Code.eval_succ]
      simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
      rw [pfun_bind_some, hst_eval (n + 1), pfun_bind_some, eval_primCode, ofNat_encode]
    let inTree : ℕ → List ℕ → Bool := fun q σ ↦
      ((List.range σ.length).all fun j ↦ (bounds j).contains (σ.getD j 0)) &&
      ((blockNU σ).all fun u ↦ !(c₀ u == q))
    have hinTree_eval : ∀ q σ, Code.eval O.jump.jump.oracle (avoidTree26Code ec₀ R q) (encode σ) =
        Part.some (if inTree q σ then 1 else 0) := by
      intro q σ
      have hc1 : Code.eval O.jump.jump.oracle
          (queryBatchCode (primCode primrec_rangeLenOfNat) (primCode primrec_checkBoundsMem)
            (bounds26Code ec₀ R)) (encode σ) =
          Part.some (if ((List.range σ.length).all fun j ↦ (bounds j).contains (σ.getD j 0))
            then 1 else 0) := by
        refine eval_queryBatchCode (q := List.range σ.length)
          (f := fun n ↦ encode (bounds n)) ?_ (fun u _ ↦ hB_eval u) ?_
        · rw [eval_primCode, ofNat_encode]
        · rw [eval_primCode]
          simp only [Nat.unpair_pair, ofNat_encode, List.map_map]
          have hget : ∀ j ∈ List.range σ.length,
              ((List.range σ.length).map ((ofNat (List ℕ)) ∘ fun n ↦ encode (bounds n))).getD j [] =
                bounds j := fun j hj ↦ by
            have hj' : j < σ.length := List.mem_range.mp hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by simpa using hj'), List.getElem_range]
            simp
          have hall_eq' : ((List.range σ.length).all fun j ↦
              (((List.range σ.length).map ((ofNat (List ℕ)) ∘ fun n ↦ encode (bounds n))).getD j
                []).contains (σ.getD j 0)) =
              ((List.range σ.length).all fun j ↦ (bounds j).contains (σ.getD j 0)) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true]
            refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
            · have h' := h j hj; rwa [hget j hj] at h'
            · have h' := h j hj; rwa [hget j hj]
          rw [hall_eq']
      have hc2 : Code.eval O.jump.jump.oracle
          (Code.comp
            (queryBatchCode (Code.comp (primCode primrec_blockNUOfNat) Code.right)
              (primCode primrec_avoidColorComb) (liftCode (liftCode ec₀)))
            (Code.pair (constCode q) idCode)) (encode σ) =
          Part.some (if ((blockNU σ).all fun u ↦ !(c₀ u == q)) then 1 else 0) := by
        rw [Code.eval_comp, Code.eval_pair, eval_constCode, eval_idCode]
        simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
        rw [pfun_bind_some]
        refine eval_queryBatchCode (q := blockNU σ) (f := c₀) ?_
          (fun u _ ↦ by rw [eval_liftCode, eval_liftCode, hc₀ u]) ?_
        · rw [Code.eval_comp, Code.eval_right, pfun_bind_some, Nat.unpair_pair, eval_primCode,
            ofNat_encode]
        · rw [eval_primCode]
          simp only [Nat.unpair_pair, ofNat_encode, List.all_map, Function.comp_def]
      rw [avoidTree26Code, Code.eval_comp, Code.eval_pair, hc1, hc2]
      simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
      rw [pfun_bind_some, eval_primCode, Nat.unpair_pair]
      cases h1 : ((List.range σ.length).all fun j ↦ (bounds j).contains (σ.getD j 0)) <;>
        cases h2 : ((blockNU σ).all fun u ↦ !(c₀ u == q)) <;>
        simp only [inTree, h1, h2, Bool.and_true, Bool.and_false, ↓reduceIte, mul_one, mul_zero,
          Bool.false_eq_true]
    have hPrefix : ∀ q σ x, inTree q (σ ++ [x]) = true → inTree q σ = true := by
      intro q σ x h
      simp only [inTree, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        List.contains_iff_mem, Bool.not_eq_true', beq_eq_false_iff_ne] at h ⊢
      refine ⟨fun j hj ↦ ?_, fun u hu ↦
        h.2 u (mem_blockNU_append_singleton_iff.mpr (Or.inl hu))⟩
      have h1 := h.1 j (by simp; omega)
      have hget : (σ ++ [x]).getD j 0 = σ.getD j 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      rwa [hget] at h1
    have hBounded : ∀ q σ x, inTree q (σ ++ [x]) = true → x ∈ bounds σ.length := by
      intro q σ x h
      simp only [inTree, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        List.contains_iff_mem] at h
      have h1 := h.1 σ.length (by simp)
      have hget : (σ ++ [x]).getD σ.length 0 = x := by simp [List.getD_eq_getElem?_getD]
      rwa [hget] at h1
    have hisInf_nil_eval : ∀ q,
        Code.eval O.jump.jump.jump.oracle
          (isInfNodeCode (bounds26Code ec₀ R) (avoidTree26Code ec₀ R q)) (encode ([] : List ℕ)) =
          Part.some (if ∀ L : ℕ, ∃ σ : List ℕ, σ.length = L ∧ inTree q σ = true then 1 else 0) :=
      fun q ↦ eval_isInfNodeCode_nil hB_eval (hinTree_eval q) (hPrefix q) (hBounded q)
    constructor
    · -- Existence of `q < R` making `inTree q` infinite (pigeonhole + telescoping).
      have hex_em :
          ∀ m, ∃ e > 0, ¬ FullMatches c₀ (stSeq (m + 1)).2.1 (evalMask (Tseq (m + 1)) e) := by
        intro m
        have h := hnoFM m
        dsimp only [StageFM] at h; push Not at h; exact h
      let em : ℕ → ℕ := fun m ↦ (hex_em m).choose
      have hem_pos : ∀ m, 0 < em m := fun m ↦ (hex_em m).choose_spec.1
      have hem_bad : ∀ m, ¬ FullMatches c₀ (stSeq (m + 1)).2.1 (evalMask (Tseq (m + 1)) (em m)) :=
        fun m ↦ (hex_em m).choose_spec.2
      obtain ⟨q, hqR, hqInf⟩ := exists_inf_fiber_of_lt
        (fun m ↦ hbd₀ _ (evalMask_pos (hT_blk (m + 1)) (hem_pos m)))
      refine ⟨q, hqR, ?_⟩
      rw [hisInf_nil_eval q]
      have hinf_q : ∀ L : ℕ, ∃ σ : List ℕ, σ.length = L ∧ inTree q σ = true := by
        intro L
        obtain ⟨m, hmL, hcm⟩ := hqInf L
        obtain ⟨col0, bs, hbs_len, hbs_mem, hbs_prop⟩ :=
          htel (m + 1) (cSeq (m + 1) (em m)) ⟨em m, hem_pos m, rfl⟩
        have hprop := hbs_prop (em m) (hem_pos m) rfl
        have hcol_q : col0 = q := hprop.1.symm.trans hcm
        have hbs_in : inTree q bs = true := by
          simp only [inTree, Bool.and_eq_true, List.all_eq_true, List.mem_range,
            List.contains_iff_mem, Bool.not_eq_true', beq_eq_false_iff_ne]
          refine ⟨fun j hj ↦ ?_, fun u hu hcuq ↦ ?_⟩
          · have hj' : j < m + 1 := by omega
            have hget : bs.getD j 0 = bs[j]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            rw [hget]
            exact hbs_mem j hj'
          · have huU : u ∈ (stSeq (m + 1)).2.1 := hblockNU_sub_U (m + 1) bs hbs_len hbs_mem u hu
            have hadd_q : c₀ (u + evalMask (Tseq (m + 1)) (em m)) = q :=
              (hprop.2 u hu).trans hcol_q
            exact hem_bad m ⟨u, huU, hcm.trans hcuq.symm, hcm.trans hadd_q.symm⟩
        refine ⟨bs.take L, by simp [List.length_take, hbs_len, show L ≤ m + 1 by omega], ?_⟩
        have hsplit : bs = bs.take L ++ bs.drop L := (List.take_append_drop L bs).symm
        rw [hsplit] at hbs_in
        generalize bs.drop L = tail at hbs_in
        induction tail using List.reverseRecOn with
        | nil => simpa using hbs_in
        | append_singleton tail x iht =>
          rw [← List.append_assoc] at hbs_in
          exact iht (hPrefix q _ x hbs_in)
      exact congrArg Part.some (ite_eq_left_iff.mpr fun h ↦ absurd hinf_q h)
    · -- For every `q < R`: decidability and extraction via `eval_leftmostPathCode`.
      intro q hqR
      refine ⟨⟨decide (∀ L : ℕ, ∃ σ : List ℕ, σ.length = L ∧ inTree q σ = true), ?_⟩, fun h1 ↦ ?_⟩
      · rw [hisInf_nil_eval q]
        exact congrArg Part.some (if_congr (by simp) rfl rfl)
      · rw [hisInf_nil_eval q, Part.some_inj] at h1
        have hinf_q : ∀ L : ℕ, ∃ σ : List ℕ, σ.length = L ∧ inTree q σ = true := by
          by_contra hnot
          simp [hnot] at h1
        obtain ⟨h, hh_eval, hh_in, hh_bd⟩ :=
          eval_leftmostPathCode hB_eval (hinTree_eval q) (hPrefix q) (hBounded q) hinf_q
        have hh_blk : IsBlockSeq h := isBlockSeq_iff.mpr fun k ↦ by
          have hk1 := hh_bd k
          have hk2 := hh_bd (k + 1)
          have hBVk := validFinSet_iff.mp (hBV (k + 1) (Nat.succ_pos k))
          have hpos_k : 0 < h k := (hBVk.2 (h k) hk1).1
          have hlt_k : h k < 2 ^ (stSeq (k + 1)).1.2.2 := (hBVk.2 (h k) hk1).2
          exact ⟨hpos_k, ((lt_two_pow_iff_log_lt hpos_k).mp hlt_k).trans_le
            (hB_ge_M (k + 1) (h (k + 1)) hk2)⟩
        have hh_avoid : ∀ e > 0, c₀ (evalMask h e) ≠ q := by
          intro e he
          have hmem := evalMask_mem_blockNU_ofFn h he
          have hin := hh_in (Nat.log 2 e + 1)
          simp only [inTree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hin
          exact hin.2 _ hmem
        have hc₀_lift : ∀ x, Code.eval O.jump.jump.jump.oracle (liftCodeIter 3 ec₀) x =
            Part.some (c₀ x) := fun x ↦ by
          have h := eval_liftCodeIter O 0 3 ec₀
          simpa using congrFun h x |>.trans (hc₀ x)
        refine ⟨h, hh_eval, hh_blk, hh_avoid,
          fun e ↦ eval_reindexPullbackCode hc₀_lift hh_eval e,
          fun e he ↦ reindexColor_lt hqR (hbd₀ _ (evalMask_pos hh_blk he)) (hh_avoid e he)⟩

end PaperLib.Computability
