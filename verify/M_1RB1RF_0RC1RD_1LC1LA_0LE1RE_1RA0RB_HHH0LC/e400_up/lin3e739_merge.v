From L3 Require lin3e20_zone lin3e714_train lin3e738_fund lin3e739_pay.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e714_train lin3e738_fund lin3e739_pay.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e727_object.scanning runsZ lin3e584_row.profile lin3e584_plan.amount savedP looseSize lin3e729_law.preservedEdge lin3e738_frame.childExact lin3e729_inner.beforeTwo.
Definition finalScale := Pnx (savedP 7).
Definition atSuffix := looseSize+finalScale+3.
Lemma last_room : looseRoom 15 finalScale looseSize.
Proof.
 unfold looseRoom,limit,finalScale,Pnx. rewrite Nat.pow_2_r.
 pose proof saved_size. pose proof loose_size. repeat split;try lia;nia.
Qed.
Lemma last_size : Z.of_nat atSuffix=2400906639%Z.
Proof. unfold atSuffix,finalScale,Pnx. pose proof saved_size. pose proof loose_size. lia. Qed.
