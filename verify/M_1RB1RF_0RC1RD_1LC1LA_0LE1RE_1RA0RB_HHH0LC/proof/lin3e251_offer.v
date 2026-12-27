From L3 Require Import e184_to_e227_upper e224_to_e483_uniform e229_to_e302_slope e232_to_e493_land e235_to_e538_residue e27_to_e38_up.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e93_sweep.
Import lin3e238_cross lin3e245_last lin3e245_fire lin3e38_up lin3e236_deposit lin3e223_place lin3e251_deposit lin3e251_action lin3e230_cost
 lin3e251_resume lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition issued4 ka d z a h :=
 exists g gf rho m s inc,
 z=(rsOf z,topSix ka,Some g,Some gf) /\
 measured4 ka (frontLast ka d z) g rho m s inc /\
 a=deposit s m inc /\
 (Z.of_nat h=thirdGap (front3 ka) gf-upperCost (front4 ka) s)%Z.
Definition leftTrain4 ka d z e Rt a R :=
 exists h, (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z a h /\ R=stored4 ka h Rt.
Lemma offer_place ka d z a Rt e :
 3<=ka -> front4 ka+5<=e -> (p4 e<=Z.of_nat a)%Z ->
 offers4 ka d z a Rt (leftTrain4 ka d z e Rt).
Proof.
 intros K D Y g gf rho m s inc St M E.
 set (G:=Z.to_N (thirdGap (front3 ka) gf)).
 assert (A:Z.of_N G=thirdGap (front3 ka) gf) by (unfold G;lia).
 destruct (place4 ka s (inc+m)%N G e Rt K (proj1 (proj1 M)) D ltac:(lia))
   as (h & P & Q & Step).
 exists (stored4 ka h Rt). split;[|exact Step].
 exists h. split;[exact P|]. split;[|reflexivity].
 exists g,gf,rho,m. exists s. exists inc.
 exact (conj St (conj M (conj eq_refl (eq_trans Q ltac:(rewrite A;reflexivity))))).
Qed.
