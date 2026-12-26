From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3w_episodes.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e212_short lin3e36_resK lin3e115_entry lin3e92_crossz lin3e83_law lin3s3_ret lin3e92_inv lin3e92_climb lin3e20_asc lin3e9_unit lin3e9_inv lin3e220_front lin3e221_blocks.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem cross_hidden ka nn b t l r (G:N) Ke W0 r0 :
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0 = [S0]^^(N.to_nat G) *> r ->
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t -> (4096<=G)%N ->
 let P:=PK ka in let i:=i6K ka b in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 lin3w_wipe.CHr (two_more ka b l) (Ke ++ btoks (blocks ka (i4K ka b) t)) W0 r0 -[tm]->+
 Arr l (blocks ka i t) P s n (G-4) r.
Proof.
 intros HK HW R K F J A M HG P i z s n. fold i in M.
 destruct (enable_down _ _ _ 2 K M ltac:(lia)) as (V & C).
 destruct (first_gap ka nn b K F J V C) as (g & H & D). fold i in D.
 set (X:=Z.to_N (tok1 ka (i4K ka b))).
 set (Xs:=map Z.to_N (map (tokJ ka (i4K ka b)) (seq 2 t))).
 destruct (decode_blocks _ _ _ K A) as (L & EX & EY).
 fold X Xs in L,EX,EY.
 destruct (climb_tokJ_reg ka nn b l Ke W0 r0 X Xs t g (remT ka i 2)
    K F J HK HW L EX EY ltac:(rewrite EX;exact H) D
    ltac:(intro Z0;exact (enable_down ka i t (t+1) K M ltac:(lia))))
   as (_ & Bs & sf & nf & Ge & Y & S1 & U & Run).
 fold (i6K ka b) in Y,U,Run. fold i in Y,U,Run.
 fold P in U,Run,S1.
 pose proof (generated_blocks ka i t Bs _ Y) as B.
 destruct M as (W & C3).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as T.
 fold z P in T.
 destruct (land_reg ka K i (2+t) ltac:(lia) W C3 z ltac:(fold P;lia)) as (T0 & Land).
 assert (N1:(Ge-bOf (S P) sf)%N=Z.to_N z) by (clear - U T T0;lia).
 rewrite <-N1 in Land.
 assert (HP:1<=P) by (unfold P,PK;lia).
 destruct (e9_unit P HP sf nf Ge G (ls l (btoks Bs)) r S1
    ltac:(clear - U T T0;lia) Land HG) as (S2 & _ & D2 & Q & Run2).
 rewrite N1 in S2,D2,Q,Run2. rewrite Z2N.id in D2,Q by (clear - T0;lia).
 fold s n in S2,D2,Q,Run2. rewrite <- (KR_KU _ HP) in D2.
 split;[exact T0|]. split;[exact S2|]. split;[clear - D2;lia|]. split;[exact Q|].
 rewrite R in Run.
 eapply progress_evstep_trans;[exact Run|].
 unfold Arr. rewrite <-B. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (6+3*sf+nf)) with (6+3*N.to_nat sf+N.to_nat nf)
    by (clear;lia). exact Run2.
Qed.
