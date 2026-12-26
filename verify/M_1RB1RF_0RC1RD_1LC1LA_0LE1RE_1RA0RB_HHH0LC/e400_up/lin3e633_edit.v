From L3 Require lin3e520_gaps lin3e539_unwind lin3e615_edit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e615_edit lin3e539_unwind lin3e520_gaps.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
Lemma refill_nonempty ds ss r t : refill ds ss r t<>[].
Proof. destruct ds,ss;discriminate. Qed.
Lemma pay_refill ds ss r t v :
 paidRows v (refill ds ss r t)=refill ds ss r (v+2).
Proof.
 assert (E:paidRows v (lin3e520_gaps.fresh t)=lin3e520_gaps.fresh (v+2)).
 { unfold lin3e520_gaps.fresh. replace (v+2-2) with v by lia. reflexivity. }
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try exact E.
 cbn [refill]. rewrite paid_cons by apply refill_nonempty. rewrite IH. reflexivity.
Qed.
