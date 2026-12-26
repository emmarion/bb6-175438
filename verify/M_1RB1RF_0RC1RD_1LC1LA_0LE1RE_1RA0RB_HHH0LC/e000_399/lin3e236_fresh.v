From L3 Require lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e228_free lin3e228_two lin3e229_facts lin3e230_cost lin3e230_tight lin3e34_tr lin3e38_up lin3e42_fast lin3e8_arith lin3e93_sweep lin3e9_unit.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e223_place lin3e226_space lin3e42_fast lin3e34_tr lin3e227_upper lin3e8_arith lin3e38_up lin3e228_free lin3e228_two lin3e229_facts lin3e230_cost lin3e230_tight lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition freshL rs y : lst := (rs,N.of_nat (y-2),None,None).
Lemma fresh_step ka d rs y :
 let st:=freshL rs y in let st1:=putL ka d st in
 hasSpace st /\ trainOnly st1 /\ length (rsOf st1)=S (length rs).
Proof.
 intros st st1. split;[exact I|]. split;[exact I|].
 change (length (newLv (KR (upperP ka)) d rs)=S (length rs)).
 unfold newLv. rewrite trR_length, map_length. reflexivity.
Qed.
Local Opaque upperP KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi newLv lin3e224_cross.bigSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Theorem fresh_price n rs y d r s :
 let ka:=level n in let st:=freshL rs y in let st1:=putL ka d st in
 (p4 (exitSize n)<=Z.of_nat y)%Z ->
 UpPre ka d st -> fits ka d st -> UpPre ka r st1 -> fits ka r st1 ->
 funded ka y (putL ka s (putL ka r st1)).
Proof.
 intros ka st st1 Y H F V W.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (cost_child (upperP ka) (regA_PL ka 1 K)) as (D & U & _).
 pose proof (proj1 (high_last _ _ _ K H F)) as A.
 pose proof (proj1 (high_last _ _ _ K V W)) as B.
 exact (conj D (conj U (frozen_room n y _ _ Y (proj1 (proj2 A)) B))).
Qed.
