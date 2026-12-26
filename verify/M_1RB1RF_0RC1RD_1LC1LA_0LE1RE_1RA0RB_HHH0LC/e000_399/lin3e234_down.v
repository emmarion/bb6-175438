From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e82_tok lin3e213_train lin3e9_inv lin3m2_ahalf lin3e221_loop lin3e233_train lin3e230_fire lin3e234_scale lin3e234_paid lin3e234_fall lin3e233_pass lin3e233_end lin3e233_middle lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition evenValue n I b :=
 let q:=third (level n) in let p:=span3 n in
 (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma room3 n I b W Z v :
 let q:=third (level n) in let p:=span3 n in
 let f:=even3 n in let V:=evenValue n I b in let g:=N.to_nat Z+(b-paid3 n) in
 middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paid3 n)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros q p f V g M H (X & L & _ & E).
 pose proof (proj2 (train_scale n)) as A. fold p q in A.
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paid3 n)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paid3_eq n) as U. fold p in U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold evenValue in V. fold q p z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Definition evenRemain n I b :=
 Z.to_nat (base (even3 n)-evenValue n I b-Z.of_nat (cOv (even3 n))).
Theorem down3 n I b W Z v :
 let q:=third (level n) in let p:=span3 n in let f:=even3 n in
 let V:=evenValue n I b in let g:=N.to_nat Z+(b-paid3 n) in
 let B:=full KE [] W v g in let t:=evenRemain n I b in
 middle q I -> (16*p4 f<=Z.of_nat b)%Z -> Rep (after3 q p I (paid3 n)) W Z ->
 forall l Bs r, exists a, (2<=a)%N /\ (8*p4 f<=Z.of_nat t)%Z /\
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] f tE)%Z /\
 cfgS (after3 q p I (paid3 n)) W (ls l (btoks Bs)) v ([S0]^^(N.to_nat Z) *> far3 n b r)
 -[tm]->+ overflow3 l Bs f a t r.
Proof.
 intros q p f V g B t M H R l Bs r.
 destruct (room3 n I b W Z v M H R) as (D & A). fold f V g B in D,A.
 destruct (discard KE [] f V B W v g (ls l (btoks Bs)) r ltac:(discriminate) D)
  as (s & m & h & _ & J & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B J Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - unfold t,evenRemain. fold f V. lia.
 - split;[exact X|]. unfold far3. rewrite <-zsplit.
   exact (evstep_progress_trans _ _ _ _ Run (T l Bs r)).
Qed.
