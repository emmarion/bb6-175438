From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_place lin3e223_lower lin3e224_cross lin3e225_short lin3e225_contact lin3e203_ret lin3e359_return lin3e371_contact lin3e371_end lin3e369_relay lin3e368_origin lin3e227_relay lin3e227_above lin3e224_merge lin3e224_class lin3e224_margin lin3e224_rear lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition throughD ka z := endHeight (qHigh ka) z.
Definition smallTrain ka z y f :=
 10<=z /\ z+5<=qHigh ka<=2*z /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 z /\ power (throughD ka z)<=Z.of_nat f)%Z.
Theorem train_short n irr k i t l z y f r c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let b:=balanceAt ka i t in let e:=throughD ka z in
 let left:=restAt ka irr (cntA (S n) irr) k l in
 let xs:=blocks ka (j+6) (twoExtra d) in
 smallTrain ka z y f -> margin ka i t -> largeExp ka i t ->
 RelayAt n irr k i t l (nextRear ka y (mk6 *> end_train z f r)) c ->
 exists u x v h, carryData ka j d u x /\
 (p4 (S e)<=Z.of_nat v /\ Z.of_nat f-power e<=Z.of_nat h /\
 Z.of_nat v=endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y) /\
 Z.of_nat h=Z.of_nat f-debtR e (endValue (qHigh ka) z (upperDebt ka b y)))%Z /\
 c -[tm]->+ underToken left xs (bigToken u x) v (trainE e h r).
Proof.
 intros ka j d b e left xs (Z0 & (L & H) & Low & Cap & Fund) M E
   (_ & _ & _ & A & T & s & m & u & x & C & D & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Y:4100<=y).
 { pose proof (compare_p4 8 z ltac:(lia)) as Q. change (65536<=p4 z)%Z in Q. lia. }
 destruct (second_merge ka i t s m u x left xs y (mk6 *> end_train z f r)
    K A T M E C D Y) as (Guard & rho & a & Paid & First).
 destruct (contact_train ka z b y rho a left xs (bigToken u x) (mk6 *> end_train z f r) K L Guard Paid
   ltac:(lia) Cap) as (Debt & Ready & Contact).
 destruct (train_stop (qHigh ka) z _ _ (highLeft left xs (bigToken u x)) f r Z0
   ltac:(lia) Debt Ready Fund) as (v & h & (V & Eq & B & F) & Last).
 exists u,x,v,h. split;[exact D|]. split;[exact (conj V (conj B (conj Eq F)))|].
 eapply progress_evstep_trans;[exact First|]. eapply evstep_trans;[exact Contact|exact Last].
Qed.
