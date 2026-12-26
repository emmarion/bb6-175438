From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_clock lin3e221_loop lin3e38_up lin3e236_fresh lin3e377_date lin3e244_cap lin3e244_move lin3e243_place lin3e243_affine lin3e243_range lin3e245_window lin3e245_last lin3e245_fund lin3e245_test lin3e246_narrow lin3e246_short lin3e244_five lin3e244_loop lin3e239_band.
Import ListNotations.
From L3 Require Import lin3e379_short lin3e379_fund lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperTests ka r v :=
 let d:=shift3 ka 4 r in let z:=both3 ka r v in
 passes3 ka 3 d z /\ funded3 ka v z /\ narrow3 ka d z /\ short4 ka z /\
 fits3 ka d z /\ digit z=3.
Lemma upper_tests n r v :
 let ka:=level n in let a:=shift3 ka 1 r in
 lifts3 ka 3 -> series3 ka r 7 ->
 (p4 (shape n)<=Z.of_nat v<=10*p4 (shape n))%Z ->
 aligned3 ka a (freshL [] v) -> upperTests ka r v.
Proof.
 intros ka a W F (L & H) A.
 pose proof (F 1 ltac:(lia)) as G. fold a in G.
 pose proof (proj1 (next_zone ka r 7 1 (freshL [] v) ltac:(unfold ka,level;lia)
    F ltac:(lia) ltac:(change (0+1<=7);lia) A I)) as Al.
 change (aligned3 ka (shift3 ka 2 r) (post3 ka a v)) in Al.
 destruct (front_both n r 7 2 a v 3 ltac:(lia) F W (proj1 (allows_range _ _ G)) L Al)
   as (P & Fund).
 destruct (short_both n r 7 2 a v ltac:(lia) F G H Al) as (Narrow & Short).
 split;[exact P|]. split;[exact Fund|]. split;[exact Narrow|]. split;[exact Short|].
 destruct (two_shapes ka r 2 (post3 ka a v) I) as (_ & _ & _ & Full & Len).
 change (full3 (both3 ka r v)) in Full.
 change (length (rsOf (both3 ka r v))=2) in Len.
 split;[exact (series_cap ka r 7 4 (rsOf (both3 ka r v)) F ltac:(lia))|].
 revert Full. generalize (both3 ka r v). intros [[[xs b] [g|]] [f|]] T;try contradiction;reflexivity.
Qed.
