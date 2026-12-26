From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e227_room lin3e288_class lin3e34_tr lin3e41_tow lin3e42_fast lin3e520_gaps lin3e537_cross lin3e539_unwind lin3e570_lift lin3e572_start lin3e615_edit lin3e626_kind lin3e633_edit lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3e539_unwind lin3e520_gaps lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
From L3 Require Import lin3e633_edit lin3e570_lift lin3e572_start lin3e537_cross lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque paidRows.
From L3 Require Import lin3e520_gaps lin3e288_class lin3e227_room lin3e213_train lin3e214_end lin3e216_room lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent paidRows.
Lemma marked_credit f r y p :
 let C:=dP f in let q:=PEof C in
 RegA C -> loneAdmission f r -> 2<=p -> payBand p q y ->
 emptySlots f r 1 (N.of_nat y) (paidRows y (lin3e520_gaps.fresh 2)) [].
Proof.
 intros C q R A B [Y _]. pose proof (pay_refill [] [] 0%Z 2 y) as E. cbn [refill] in E. rewrite E.
 change (emptySlots f r 1 (N.of_nat y) (lin3e520_gaps.fresh (y+2)) []).
 split.
 - apply fresh_present.
   change (B0of C (dM f)<=Z.of_N (N.of_nat (y+2-2)))%Z.
   apply large_B0;[exact R|exact (max_width _ (proj1 (proj1 A)))|].
   pose proof (compare_p4 (6+(C+C)) (p+q) ltac:(unfold q,PEof;lia)) as T.
   rewrite p4plus, (p4plus C C) in T. change (p4 6) with 4096%Z in T. pose proof (four_pos C). nia.
 - replace (N.of_nat y) with (N.of_nat (y+2-2)) by lia. split;reflexivity.
Qed.
