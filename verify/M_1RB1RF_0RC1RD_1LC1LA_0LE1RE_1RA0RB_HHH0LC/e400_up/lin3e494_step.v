From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e213_pair lin3e115_entry lin3e216_room lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e35_size lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e221_place lin3e493_land lin3e493_merge lin3e493_tail lin3e494_front lin3e494_follow lin3e486_front lin3e221_full lin3e494_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem stripe_merge ka a t w l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 -> 4100<=w ->
 let i:=a+2 in let j:=2+t in
 exists rho m, paidM ka i j rho m /\
 placed ka a t (two_in ka a l) w r -[tm]->+ mergedM ka l (stripe ka i t) w r rho m.
Proof.
 intros H I J W i j.
 pose proof (hl_K ka ltac:(lia)) as L.
 set (G:=(6*LpN (PK ka))%N).
 set (R:=trainS (PK ka) (N.of_nat w) r).
 pose proof (stripe_wipe ka a t l G R H I) as Q.
 destruct (follow ka a t l G R H I J ltac:(unfold G;clear - L;lia))
    as (Y & S1 & U & D & P).
 unfold G in Q,P.
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in Q by (rewrite LpN_eq;lia).
 fold i j in Y,S1,U,D,P.
 destruct (early_merge ka i j l (stripe ka i t) w r _ _ H ltac:(unfold j;lia)
   (supported j ltac:(unfold j;lia)) ltac:(unfold i,j;lia) W Y S1 U D) as (rho & m & M & Run).
 exists rho,m. split;[exact M|].
 exact (progress_trans _ _ _ _ Q (evstep_progress_trans _ _ _ _ P Run)).
Qed.
Lemma ample_band ka i t w z :
 3<=ka -> bandR ka i (2+t)=true -> S (sizeM ka)<=z ->
 (2*p4 z<=Z.of_nat w)%Z ->
 overOK ka i t w /\ (p4 z<=Z.of_nat (residueM ka i (2+t) w))%Z.
Proof.
 intros K H Q W. unfold bandR in H. apply Z.leb_le in H.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling (PK ka) (szPL ka 0 K) (remT ka i (2+t))
   ltac:(unfold PK;lia) ltac:(lia)) as M.
 change (2*billM ka i (2+t)<3*4^Z.of_nat (sizeM ka))%Z in M.
 rewrite <-p4_eq in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 assert (N:5<=sizeM ka) by (unfold sizeM,PEof,PK;lia). pose proof (lin3e38_lvk.p4_lin _ N) as U.
 rewrite <-p4_eq in U. pose proof (proj1 (cOv_spec (sizeM ka))).
 unfold overOK,residueM,remain,signedM. lia.
Qed.
Theorem stripe_return ka a t w l r z :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 ->
 S (sizeM ka)<=z -> (2*p4 z<=Z.of_nat w)%Z ->
 let i:=a+2 in let j:=2+t in
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\ sufficient ka (countM ka i j) /\
 placed ka a t (two_in ka a l) w r -[tm]->+
 returned ka i t l (countM ka i j) (frozenM ka i t w r).
Proof.
 intros H I J Z W i j. assert (K:3<=ka) by lia.
 pose proof (compare_p4 6 z ltac:(unfold sizeM,PEof,PK in Z;lia)) as A.
 change (4096<=p4 z)%Z in A.
 destruct (early_data ka i j H ltac:(unfold j;lia) ltac:(unfold i,j;lia)) as (_ & [Y _] & _ & F).
 destruct (ample_band ka i t w z K F Z W) as (O & B).
 destruct (stripe_merge ka a t w l r H I J ltac:(lia)) as (rho & m & M & Run).
 fold i j in M,Run.
 destruct (choose_merge ka i j rho m w l (stripe ka i t) 0 r M ltac:(lia)) as (Q & _ & _ & _ & T).
 destruct (T O) as (_ & X). split;[exact B|]. split;[apply carry_funds;lia|].
 exact (progress_trans _ _ _ _ Run (evstep_progress_trans _ _ _ _ Q X)).
Qed.
