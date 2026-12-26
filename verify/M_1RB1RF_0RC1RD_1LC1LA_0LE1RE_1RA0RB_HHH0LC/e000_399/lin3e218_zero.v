From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold lin3e190_merge lin3e191_boundary.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e82_tok lin3e213_train lin3e213_pair lin3e216_five lin3e217_train lin3e126_foldz lin3e218_space lin3e218_limit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition width0 z := S (S z).
Definition free0 z V h :=
 Z.to_nat (Z.of_nat h+lin3e213_contact.base (width0 z)-credit z V).
Definition count0 z V b :=
 Z.to_nat (Z.of_nat b+10+credit z V+bias [] (width0 z) tE).
Definition zero0 z V b l h r :=
 scene (evenF (width0 z)) 0 l (count0 z V b) (free0 z V h) r.
Lemma space0 z V h :
 10<=z -> (2<=V)%Z -> (bill z<=credit z V)%Z -> slack z h ->
 let k:=Z.to_nat (fee z) in let q:=width0 z in
 k+12*q<=h /\ (12*Z.of_nat q<=credit z V-Z.of_nat k)%Z /\
 (Z.of_nat (free0 z V h)=Z.of_nat h+lin3e213_contact.base q-credit z V)%Z /\
 (200*p4 z<=Z.of_nat (free0 z V h))%Z.
Proof.
 intros Z0 L C G k q.
 pose proof (fee_nonneg z).
 pose proof (lin3e38_lvk.p4_lin _ ltac:(exact (Nat.le_trans 5 10 z ltac:(lia) Z0))) as P.
 rewrite <-p4_eq in P.
 pose proof (base_range q).
 unfold slack in G. unfold bill in C.
 unfold free0,credit,k,q,width0 in *. lia.
Qed.
Lemma zero_balance z V b h :
 (Z.of_nat (free0 z V h)=Z.of_nat h+lin3e213_contact.base (width0 z)-credit z V)%Z ->
 let F:=evenF (width0 z) in let g:=free0 z V h in
 cutoff F 0 g (credit z V-Z.of_nat h+bias [] (width0 z) tE)%Z /\
 b+(10+h)-(cellsFN F 0+g)=count0 z V b.
Proof.
 intros H F g. unfold lin3e213_contact.base in H. fold F g in H.
 split.
 - split;[apply N.le_0_l|]. split;[unfold offset;lia|left;reflexivity].
 - unfold count0. unfold psi in H. lia.
Qed.
Theorem clear_dv q p d B l r h last :
 let z:=p+q in let V:=trv p (oddValue q d) in
 10<=z -> (bill z<=credit z V)%Z -> slack z h ->
 tail0 q p d B l (endpart h r) last ->
 (200*p4 z<=Z.of_nat (free0 z V h))%Z /\
 last -[tm]->* zero0 z V (B+trainMass p) l h r.
Proof.
 intros z V Z0 C A (R & U & X & n & L & E & M & ->).
 fold z V in U. fold V in E,R. fold z in L.
 assert (Y:(2<=V)%Z) by (pose proof (four_pos 0);lia).
 destruct (space0 _ _ _ Z0 Y C A) as (G & GV & H & F).
 split;[exact F|].
 destruct (select0 z V R Y C) as (J & T).
 set (k:=Z.to_nat (fee z)) in *. set (a:=h-k).
 assert (Z1:k+a=h) by (unfold a;lia).
 assert (RX:Rep (KE,[0],z,V) X 2).
 { split;[intro B0;rewrite B0 in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv [0]) with 0%Z. lia. }
 destruct (vendVC_ok _ _ _ T _ _ RX l n ([S0]^^a *> r)) as (W & i & m & D & P & Q).
 rewrite Nat2N.id in P,Q. cbn [clS] in Q. destruct D as (NE & WQ & HK & EW).
 unfold Eh in EW. change (hv []) with 0%Z in EW.
 set (b:=B+trainMass p) in *.
 assert (DW:data KE [] (width0 z) (credit z V-Z.of_nat h) (b+(10+h)) W m (N.to_nat i+a)).
 { split;[exact NE|]. split;[exact HK|]. split;[exact WQ|].
   split;[split;rewrite WQ;unfold width0 in *;lia|]. split;[lia|unfold full;lia]. }
 destruct (zero_balance z V b h H) as (Cut & Eq).
 pose proof (converge KE _ _ _ _ _ _ _ l r 0 (free0 z V h)
   ltac:(discriminate) DW Cut) as O.
 unfold packet in O. cbn [normal kT] in O. unfold evenF in Eq. rewrite zsplit,Eq in O.
 unfold endpart. rewrite <-Z1 at 1. rewrite zsplit.
 eapply evstep_trans;[exact P|exact O].
Qed.
