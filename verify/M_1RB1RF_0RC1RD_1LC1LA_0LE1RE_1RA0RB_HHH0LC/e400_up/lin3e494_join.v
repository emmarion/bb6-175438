From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e359_end lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e486_front lin3e220_choice lin3e222_guard lin3e20_zone lin3e213_pair lin3e222_child lin3e222_values lin3e223_place lin3e203_ret lin3e491_fund lin3e370_initial lin3e494_cycle lin3e494_front lin3e492_up lin3e223_cycle lin3e222_pair lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid20 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x, let g:=cycleRear ka 12 1 W in let w:=produced ka 12 1 in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka 12 3) /\
 (p4 z<=2*Z.of_nat (afterChild ka g) /\ 0<signedM ka 18 5 w)%Z /\
 childNumbers ka 18 5 w s x /\
 src -[tm]->+ ascent ka (from_index (S n) Fb 20) (stripe ka 18 3) s x g
   (mk6 *> end_train z f R).
Lemma peel_three n Fb : let ka:=level n in
 from_index (S n) Fb 14 =
 two_in ka 12 (two_in ka 14 (two_in ka 16 (from_index (S n) Fb 20))).
Proof.
 intro ka. unfold from_index.
 replace (cntA (S n) false-14) with (S (S (S (S (S (S (cntA (S n) false-20)))))))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
Theorem funded_cycle n Fb R d src : 6<=level n ->
 funded14 n Fb R d src -> paid20 n Fb R d src.
Proof.
 intros K (f & W & (Far & L & U) & Run).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 assert (D:S (S (sizeM ka))<=z).
 { pose proof (proj1 (wideD ka)) as V. fold z in V. unfold upperP,Pnx in V.
   unfold sizeM,PEof. lia. }
 set (r:=mk6 *> end_train z f R) in *.
 set (l:=from_index (S n) Fb 20).
 rewrite peel_three in Run.
 destruct (early_cycle ka 12 1 W l r z ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D L)
   as ((B & E) & (T & A) & rho & m & M & Go).
 destruct (cycle_ascent ka _ rho m _ l (stripe ka 18 3) r ltac:(lia) B M E T)
    as (Sign & s & x & N & Last).
 exists f,W,s,x. split;[exact (conj Far (conj L U))|].
 split;[exact (conj B E)|]. split;[exact (conj A Sign)|]. split;[exact N|].
 eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Go|exact Last].
Qed.
Theorem regular_twenty n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 paid20 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. apply funded_cycle;[exact K|].
 exact (funded_open n gd R e ltac:(lia) D G).
Qed.
