From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3r20_round lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e212_short lin3e203_ret lin3e36_resK lin3e213_pair lin3e210_pair lin3e115_entry lin3e216_gap lin3e215_five lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e126_foldz lin3e218_space lin3e218_limit lin3e218_zero lin3e218_return lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition incoming n a v l g h r :=
 let ka:=S (S n)+2 in
 atNext ka a v (two_more ka a l)
  (end_train (countT ka) g (mk6 *> end_train (sizeV (t0 n)) h r)).
Definition ready_pair n nn a v g h :=
 let ka:=S (S n)+2 in fitsK ka nn /\ a+4<=nn /\ EntryOKb ka a=true /\
 (p4 (S (countT ka))<=Z.of_nat v<=3*p4 (S (countT ka)))%Z /\
 (p4 (countT ka)<=Z.of_nat g<=p4 (height ka))%Z /\ slack (depth n) h.
Lemma counter_lower z V b : (bill z<=credit z V)%Z ->
 16*z<=count0 z V b.
Proof.
 intro A. unfold count0,bill,fee,width0,mdeZ,bias,normal in *.
 cbn [baseF tlen tc length] in *. nia.
Qed.
Definition proceeds n a v rho k g h :=
 let z:=depth n in let V:=outputV n a v g in let b:=outputB n a v rho k g in
 (196*p4 z<=Z.of_nat (residue0 z V h))%Z /\ 16*z<=count0 z V b.
Theorem pair_return n nn a v l g h r :
 ready_pair n nn a v g h ->
 let ka:=S (S n)+2 in
 exists rho k, shortfall ka a v rho k /\ proceeds n a v rho k g h /\
 incoming n a v l g h r -[tm]->+ stackOut n a v rho k g l h r.
Proof.
 intros (F & J & G & B & (Y & Y1) & A) ka. set (t:=sizeV (t0 n)).
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (pair_stop ka nn a v l g (mk6 *> end_train t h r) K F J G B Y)
   as (rho & k & mid & last & H & Q & T & M).
 destruct (scale_room n) as (D & E & _).
 pose proof (two_inputs ka a v rho k l g t h r K G
    (Nat.le_trans 1 10 _ ltac:(lia) D) E Y1 T) as P.
 destruct (to_stack n a v rho k g l h r mid last _ Q P A) as (U & R).
 exists rho,k. split;[exact H|]. split;[|exact (progress_trans _ _ _ _ M R)].
 split;[exact U|]. apply counter_lower.
 pose proof (proj1 (older_sizes n)) as Z.
 destruct Q as (_ & _ & _ & _ & _ & L & _).
 pose proof (four_pos 0).
 apply second_credit;[exact D|unfold height in Z;rewrite Z;lia|fold ka;lia].
Qed.
