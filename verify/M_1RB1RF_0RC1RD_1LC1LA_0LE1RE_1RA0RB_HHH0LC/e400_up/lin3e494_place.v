From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e89_climb lin3e83_law lin3e92_inv lin3e9_inv lin3e9_unit lin3e212_merge lin3s3_ret lin3e486_front lin3e493_land lin3e494_front lin3e494_follow lin3e221_place lin3e12_place.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition placed ka i t l w r :=
 walkS l (stripe ka i t) (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Definition returned ka i t l m r :=
 walkS l (stripe ka i t) (N.of_nat (5+m)) r.
Theorem early_placement ka a t m l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 -> sufficient ka m ->
 let i:=a+2 in let w:=gapAfter ka i t m in
 4100<=w /\ (Z.of_nat m-1=expense ka i t+Z.of_nat w)%Z /\
 returned ka a t (two_in ka a l) m r -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros H J B M i w. assert (K:3<=ka) by lia.
 set (G:=N.of_nat (m+3)).
 pose proof (stripe_wipe ka a t l G r H J) as Run.
 destruct (follow ka a t l G r H J B ltac:(unfold G,sufficient in *;lia)) as (Y & S1 & U & D & P).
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
