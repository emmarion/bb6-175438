From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e83_law lin3s3_ret lin3e92_inv lin3e89_climb lin3e35_size lin3e9_unit lin3e9_inv lin3e220_merge lin3e220_choice lin3e221_place lin3e493_land lin3e494_front lin3e486_front lin3e221_full lin3e494_place lin3e494_step lin3e222_guard lin3e222_child lin3e222_pair lin3e222_five lin3e38_cyc lin3e223_cycle lin3e506_follow lin3e506_merge lin3e494_cycle lin3e12_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lowerPair ka i t :=
 lowerTrail ka i t /\ lowerMerge ka i (2+t).
Theorem full_stripe ka a t w l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> lowerPair ka (a+2) t -> 4100<=w ->
 let i:=a+2 in let j:=2+t in
 exists rho m, paidM ka i j rho m /\
 placed ka a t (two_in ka a l) w r -[tm]->+ mergedM ka l (stripe ka i t) w r rho m.
Proof.
 intros H I J W i j. destruct J as (J & M0).
 pose proof (hl_K ka ltac:(lia)) as L.
 set (G:=(6*LpN (PK ka))%N).
 set (R:=trainS (PK ka) (N.of_nat w) r).
 pose proof (stripe_wipe ka a t l G R H I) as Q.
 destruct (full_follow ka a t l G R H I J ltac:(unfold G;clear - L;lia))
    as (Y & S1 & U & D & P).
 unfold G in Q,P.
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in Q by (rewrite LpN_eq;lia).
 fold i j in Y,S1,U,D,P.
 destruct (full_lower_merge ka i j l (stripe ka i t) w r _ _ H ltac:(unfold j;lia)
   M0 ltac:(unfold i,j;lia) W Y S1 U D) as (rho & m & M & Run).
 exists rho,m. split;[exact M|].
 exact (progress_trans _ _ _ _ Q (evstep_progress_trans _ _ _ _ P Run)).
Qed.
Theorem full_return ka a t w l r z :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> lowerPair ka (a+2) t ->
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
 destruct (full_stripe ka a t w l r H I J ltac:(lia)) as (rho & m & M & Run).
 fold i j in M,Run.
 destruct (choose_merge ka i j rho m w l (stripe ka i t) 0 r M ltac:(lia)) as (Q & _ & _ & _ & T).
 destruct (T O) as (_ & X). split;[exact B|]. split;[apply carry_funds;lia|].
 exact (progress_trans _ _ _ _ Run (evstep_progress_trans _ _ _ _ Q X)).
Qed.
Theorem full_place ka a t m l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> lowerTrail ka (a+2) t -> sufficient ka m ->
 let i:=a+2 in let w:=gapAfter ka i t m in
 4100<=w /\ (Z.of_nat m-1=expense ka i t+Z.of_nat w)%Z /\
 returned ka a t (two_in ka a l) m r -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros H J B M i w. assert (K:3<=ka) by lia.
 set (G:=N.of_nat (m+3)).
 pose proof (stripe_wipe ka a t l G r H J) as Run.
 destruct (full_follow ka a t l G r H J B ltac:(unfold G,sufficient in *;lia)) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P. unfold G in P,Run.
 destruct (can_place ka i t m M Y) as (W & V). fold w in W,V.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 assert (Pl:placeB p s (N.of_nat (m+3)-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. unfold expense,fixedCost in V.
   fold p z in V. fold p. unfold sufficient in M. clear - D V M. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as R.
 rewrite dts_train in R by (unfold p,PK;lia).
 assert (L:Z.of_N (6+3*s+k)=tokJ ka i (2+t)).
 { pose proof (proj1 (early_data ka i (2+t) H ltac:(lia) ltac:(unfold i;lia))) as T.
   fold z p in T. clear - U T. lia. }
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in Run by lia.
 split;[exact W|]. split;[exact V|].
 eapply progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe.
 unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - L;lia). exact R.
Qed.
Definition lowerCycle ka i t :=
 lowerPair ka (i+2) (S t) /\ lowerTrail ka (i+4) (S t) /\ lowerPair ka (i+6) (S (S t)).
Theorem full_cycle ka i t W l r z :
 6<=ka -> 2*(2+S t)+5<=i+2 -> i+6<=12*ka -> lowerCycle ka i t ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 let L:=two_in ka i (two_in ka (i+2) (two_in ka (i+4) l)) in
 (4100<=w /\ Z.of_nat w=cycleGap ka i (2+t)) /\
 (ccUK ka<=Z.of_nat g /\ p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (i+6) (S (S (2+t))) rho m /\
 placed ka i (S t) L W r -[tm]->+
 mergedM ka l (stripe ka (i+6) (S (S t))) w (olderGap ka g r) rho m.
Proof.
 intros H I J (B & B1 & B2) U V g w L.
 destruct (full_return ka i (S t) W (two_in ka (i+2) (two_in ka (i+4) l)) r z
   H ltac:(lia) B ltac:(lia) V) as (G & F & P).
 replace (2+S t) with (S (2+t)) in F,P,G by lia.
 destruct (pay_bound ka z g ltac:(lia) U G) as (D & R).
 destruct (full_place ka (i+2) (S t) _ (two_in ka (i+4) l) (frozenM ka (i+2) (S t) W r) H
   ltac:(lia) ltac:(replace (i+2+2) with (i+4) by lia;exact B1) F) as (A & _ & Q).
 replace (i+2+2) with (i+4) in A,Q by lia. fold w in A,Q.
 destruct (full_stripe ka (i+4) (S (S t)) w l (olderGap ka g r) H
   ltac:(lia) ltac:(replace (i+4+2) with (i+6) by lia;exact B2) A) as (rho & m & M & X).
 replace (i+4+2) with (i+6) in M,X by lia.
 replace (2+S (S t)) with (S (S (2+t))) in M by lia.
 split;[exact (conj A (placed_gap ka i t H I ltac:(lia)))|].
 split;[exact (conj D R)|]. exists rho,m. split;[exact M|].
 eapply progress_trans;[exact P|]. eapply progress_trans;[exact Q|exact X].
Qed.
