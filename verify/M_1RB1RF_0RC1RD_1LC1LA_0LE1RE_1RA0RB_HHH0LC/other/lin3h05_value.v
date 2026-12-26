From BusyCoq Require Helper.
From L3 Require lin3e221_loop.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e216_room lin3e361_merge lin3e361_end lin3e361_train lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e203_ret lin3e213_pair lin3e214_five lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3e218_return lin3e93_sweep lin3h04_contact lin3e225_return lin3e225_start.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma contact_value n g b y h (l:side) (X:N) (r:side) :
 let ka:=S (S n)+2 in let q:=PK ka in
 short_space q g ->
 (p4 (S q)+12*Z.of_nat (sizeE q)<=Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (p4 (countT ka)<=Z.of_nat y<=p4 (height ka))%Z -> slack (depth n) h ->
 (0<=contactV n g b y)%Z.
Proof.
 intros ka q F (B0 & B1) (Y0 & Y1) A.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 destruct (value_wide q g F) as (Cap & Low).
 set (t:=sizeV (t0 n)). set (left:=ls l (btoks [X])).
 set (d:=contactD q g b). set (B:=trainBill q g+b).
 set (rest:=endpart y (mk6 *> end_train t h r)).
 destruct (merge_short q g b left (rearPair n y h r) F B0) as (W & n0 & h0 & Dt & Run1).
 assert (Vd:value (sizeE q) d=(valueE q g-Z.of_nat b)%Z) by (unfold value,d,contactD;lia).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 pose proof (lin3e38_lvk.p4_lin (countT ka) ltac:(unfold countT,tsize;lia)) as Lin.
 rewrite <-p4_eq in Lin. rewrite fourS in CP,B1.
 pose proof (base_range (sizeE q)) as BR.
 assert (SZ:(Z.of_nat (sizeE q)<=2*Z.of_nat (countT ka))%Z)
   by (unfold q,sizeE,tailSize,countT,tsize,PK;lia).
 pose proof (four_pos (countT ka)) as Pc.
 assert (Dpos:(0<d)%Z) by (unfold d,contactD;lia).
 rewrite <-Vd in Dt.
 destruct (canonical _ _ _ _ _ _ left (rearPair n y h r) Dpos Dt) as (Rdy & Run2).
 destruct (ranges ka K) as (E & _ & _).
 assert (P0:PairInv (sizeM ka) (countT ka) d B left rest
    (point (sizeM ka) d B left (rearPair n y h r))).
 { split;[split;[unfold sizeM,PEof;lia|rewrite <-SM,Vd;lia]|].
   split;[rewrite <-SM;exact Rdy|].
   unfold rearPair. fold ka t. rewrite split_train by lia. reflexivity. }
 pose proof P0 as P1. rewrite E in P1.
 assert (Gp:28*sizeM ka+36<=gap (firstT ka)).
 { pose proof (gapZ (firstT ka)) as GZ. rewrite <-E in GZ. lia. }
 destruct (across_train _ _ _ _ _ _ _ P1 Gp) as (mid & last & R3 & _ & R4 & Tail).
 rewrite <-E in Tail.
 assert (Hi:(3*value (sizeM ka) d<=5*p4 (sizeM ka))%Z) by (rewrite <-SM,Vd;lia).
 destruct (dv_stop_wide _ _ _ _ _ _ _ _ (train_sizes ka K) Hi Y0 Tail) as (Test & R5).
 destruct (scale_room n) as (D & Eh & _). fold ka t in D,Eh.
 pose proof (next_contact_wide _ _ _ _ _ t left h r (train_sizes ka K) Hi
   ltac:(lia) Eh Y1 Test) as PO.
 destruct (older_sizes n) as (Q & _). fold ka t in Q.
 pose proof (four_pos 0) as Pos.
 assert (U:(0<=trainOut (sizeM ka) (countT ka) d)%Z)
   by (destruct Tail as (_ & U & _);lia).
 pose proof (second_credit (sizeM ka) (countT ka) d y t D
    ltac:(unfold height in Q;lia) U) as Cr.
 destruct (second_train n _ _ _ _ _ PO) as (out & R6 & Tl).
 destruct Tl as (_ & U2 & _).
 pose proof (four_pos 0) as P00.
 unfold contactV,contactE. cbv zeta in U2 |- *. unfold d,t,q,ka in U2 |- *. lia.
Qed.
From L3 Require Import lin3e363_upper.
Local Open Scope nat_scope.
Lemma contact_count n g b y :
 let ka:=S (S n)+2 in let q:=PK ka in
 short_space q g ->
 (Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (Z.of_nat y<=p4 (height ka))%Z -> (0<=contactV n g b y)%Z ->
 (Z.of_nat (count0 (depth n) (contactV n g b y) (contactB n g b y))<=110*p4 (depth n))%Z.
Proof.
 intros ka q F B Y V.
 destruct (upper_scales n) as (D & T & L & W). cbv zeta in D,T,L,W. change (lin3e221_loop.level n) with ka in D,T,L.
 assert (Z0:5<=depth n) by (unfold depth,sizeV;lia).
 pose proof (return_cost q g F) as C. cbv zeta in C.
 pose proof (compare_p4 q (depth n) ltac:(unfold q;lia)) as C1.
 pose proof (compare_p4 _ _ T) as C2. pose proof (compare_p4 _ _ L) as C3.
 pose proof (four_pos (depth n)) as Pz.
 unfold contactB. fold ka q.
 apply (return_limit (depth n) (trainBill q g+b) (countT ka) (sizeV (t0 n)) y
   (contactV n g b y) Z0 (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) T) W);[lia|lia|exact V].
Qed.
