From L3 Require lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3e653_find lin3e765_back lin3e766_base lin3e766_rows lin3e766_view lin3e767_back.
From Coq Require Import String List Arith Lia NArith ZArith.
From L3 Require Import lin3e584_plan.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e584_row lin3e653_find.
Import ListNotations.
From L3 Require Import lin3e765_back.
Local Open Scope nat_scope.
Local Opaque profile amount lin3e634_seed.next_input lin3e763_chain.windowRows lin3e729_inner.beforeTwo.
From L3 Require Import lin3e766_view lin3e766_rows lin3e767_back.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart.
From L3 Require Import lin3e766_base.
Local Open Scope nat_scope.
Local Opaque fourthRuns.
Fixpoint behind k z T :=
 match z with
 | 0 => T
 | S i => let d:=profile k (S i) in let r:=amount k (S i) in let m:=indexAge k i in
          behind k i (retryRow d r (limitAt d r m) m T)
 end.
Lemma above_four k z T : aboveRuns k z T=fourthRuns k (behind k z T).
Proof. revert T. induction z; intro T;[reflexivity|apply IHz]. Qed.
Definition tailOf k j w R :=
 let a:=k-7-j in behind k j (shiftRuns k j a (runsZ (dP (profile k (S j+a))) w R)).
