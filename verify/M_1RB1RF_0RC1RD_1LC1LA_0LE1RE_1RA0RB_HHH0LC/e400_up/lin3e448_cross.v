From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e36_resK lin3e368_origin lin3e137_cnt lin3e221_blocks lin3e221_place lin3e35_size lin3e221_cross lin3e20_asc lin3e9_unit lin3e212_merge lin3e92_inv.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition before_merge ka i t w l r :=
 let P:=PK ka in let z:=Z.to_N (remT ka i (2+t)) in
 Arr l (blocks ka i t) P (exS P z) (exN P z) (6*LpN P-4) (trainS P (N.of_nat w) r).
Definition arrival_data ka i t :=
 let P:=PK ka in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z.
Theorem cross_placed n irr k t w l r c nn :
 let ka:=level n in let i:=firstIndex irr k in let N:=cntA (S n) irr in
 2*S k<=N -> fitsK ka nn -> pairBase ka irr k+4<=nn ->
 enables ka i t -> slot n irr k t (Placed w) l r c ->
 arrival_data ka i t /\
 c -[tm]->+ before_merge ka i t w (restAt ka irr N (S k) l) r.
Proof.
 intros ka i N C F J E (I & _ & A & _ & ->).
 fold ka N in I,A |- *.
 rewrite (split_at ka irr N k l I C).
 pose proof (proj1 (index_step ka irr k I)) as X. fold i in X.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (hl_K ka K) as L.
 rewrite <-X in E.
 destruct (cross_all ka nn _ t (restAt ka irr N (S k) l) (trainS (PK ka) (N.of_nat w) r)
    (6*LpN (PK ka)) K F J A E ltac:(clear - L;lia)) as (Y & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 rewrite <-X. exact (conj (conj Y (conj S1 (conj U D))) P).
Qed.
