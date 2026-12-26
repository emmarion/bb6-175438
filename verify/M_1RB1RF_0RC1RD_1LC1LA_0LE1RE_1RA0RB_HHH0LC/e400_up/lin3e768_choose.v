From L3 Require lin3e227_upper lin3e41_fin lin3e41_tow lin3e565_tail lin3e566_law lin3e570_row lin3e653_start lin3e671_return lin3e766_base lin3e766_roll lin3e767_paid lin3e768_both.
From Coq Require Import String List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e41_tow lin3e570_row lin3e565_tail lin3e566_law lin3e41_fin lin3e653_start lin3e671_return.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e729_inner.beforeTwo.
From L3 Require Import lin3e766_roll lin3e766_base lin3e767_paid lin3e566_law lin3e227_upper lin3e768_both.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque horizonY horizonX rowPrice tollL.
Definition missing m y (x t:Z) :=
 andb (andb (Nat.ltb y m) (Nat.eqb (y mod 2) 0)) (Z.ltb x t).
Lemma missing_iff d r i m y :
 missing m y (rowPrice d r y) (tollL (dP d))=false <-> retryTest d r i m y.
Proof.
 unfold missing,retryTest. rewrite !Bool.andb_false_iff,Nat.ltb_ge,Nat.eqb_neq,Z.ltb_ge.
 pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). lia.
Qed.
Definition extra k :=
 let d:=d4K k 0 0 0 in let y:=horizonY k in
 missing (thirdLength (horizonX k)) y (rowPrice d (thirdValue k 0) y) (tollL (dP d)).
Definition needsCarry k := Nat.eqb (horizonY k mod 4) 0.
Definition rear k :=
 if extra k then
   if needsCarry k then bothThird k else paidThird k
 else thirdRuns k.
Lemma test_old k : extra k=false <-> lowerTests retryTest k.
Proof. exact (missing_iff (d4K k 0 0 0) (thirdValue k 0) 2 (thirdLength (horizonX k)) (horizonY k)). Qed.
