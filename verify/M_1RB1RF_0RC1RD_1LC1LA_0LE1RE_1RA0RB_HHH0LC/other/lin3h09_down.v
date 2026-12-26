From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e197_span.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3c3_marker lin3e82_word lin3e107_cfold lin3e190_merge lin3e213_contact lin3e38_lvk lin3e82_tok lin3e213_train lin3e9_inv lin3m2_ahalf lin3e232_odd lin3e234_fall lin3e233_pass lin3e233_end lin3e233_mark lin3e233_train lin3e233_middle lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Definition paidG p := Z.to_nat (p4 p).
Lemma paidG_eq p : Z.of_nat (paidG p)=p4 p.
Proof. unfold paidG. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
Definition evenValueG q p I b := (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma room_any q p I b W Z v :
 let f:=3+z3 q p in let V:=evenValueG q p I b in let g:=N.to_nat Z+(b-paidG p) in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paidG p)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros f V g A M H (X & L & _ & E).
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paidG p)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paidG_eq p) as U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold evenValueG in V. fold z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Definition evenRemainG q p I b :=
 Z.to_nat (base (3+z3 q p)-evenValueG q p I b-Z.of_nat (cOv (3+z3 q p))).
Theorem down_any q p I b W Z v :
 let f:=3+z3 q p in
 let V:=evenValueG q p I b in let g:=N.to_nat Z+(b-paidG p) in
 let B:=full KE [] W v g in let t:=evenRemainG q p I b in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z -> Rep (after3 q p I (paidG p)) W Z ->
 forall l Bs r, exists a, (2<=a)%N /\ (8*p4 f<=Z.of_nat t)%Z /\
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] f tE)%Z /\
 cfgS (after3 q p I (paidG p)) W (ls l (btoks Bs)) v ([S0]^^(N.to_nat Z) *> [S0]^^(b-paidG p) *> r)
 -[tm]->+ overflow3 l Bs f a t r.
Proof.
 intros f V g B t Sc M H R l Bs r.
 destruct (room_any q p I b W Z v Sc M H R) as (D & A). fold f V g B in D,A.
 destruct (discard KE [] f V B W v g (ls l (btoks Bs)) r ltac:(discriminate) D)
  as (s & m & h & _ & J & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B J Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - unfold t,evenRemainG. fold f V. lia.
 - split;[exact X|]. rewrite <-zsplit.
   exact (evstep_progress_trans _ _ _ _ Run (T l Bs r)).
Qed.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3c3_marker lin3e82_word lin3e107_cfold lin3e190_merge lin3e213_contact lin3e38_lvk lin3e82_tok lin3e213_train lin3e9_inv lin3m2_ahalf lin3e233_middle lin3e232_odd lin3e233_word lin3e233_mark lin3e233_train lin3e51_sweepv lin3e233_end lin3e233_pass lin3e93_sweep.
Local Open Scope nat_scope.
Lemma tail_any p b r : mk6 *> lin3e197_span.behind (S (S p)) b r=objsV [lastObj p b] r.
Proof.
 unfold lin3e197_span.behind,lastObj.
 replace (S (S p)-1) with (S p) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S p)). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S p)))) with (6*Lp (S p)) by lia.
 reflexivity.
Qed.
Theorem pass_any p b q s G j h :
 let I:=atOdd q s G in
 scales3 q p -> middle q I -> oddHit q j h (shortOdd q s G) ->
 (p4 p<=Z.of_nat b)%Z ->
 forall l m r, exists dst,
 scene (FO q t1) j l m h (mk6 *> lin3e197_span.behind (S (S p)) b r) -[tm]->* dst /\
 afterTrain q p I l b r dst /\
 exists W Z u X,
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep (after3 q p I b) W Z /\
 dst=cfgS (after3 q p I b) W l u ([S0]^^(N.to_nat Z) *> r) /\
 u+clS (after3 q p I b) W+N.to_nat Z=m+clS (firstOdd q I) X+h+olen1 (lastObj p b).
Proof.
 intros I A M H B l m r.
 destruct (odd_word q j h s G ltac:(destruct A;lia) H M) as (X & R & C).
 destruct (vobjXC_ok _ _ _ (end3 q p I b A M B) X _ R l m r)
   as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T. rewrite C,tail_any.
 eexists. split;[exact Run|]. split.
 - exists W,Z,u. exact (conj Y eq_refl).
 - exists W,Z,u,X. exact (conj R (conj Y (conj eq_refl T))).
Qed.
