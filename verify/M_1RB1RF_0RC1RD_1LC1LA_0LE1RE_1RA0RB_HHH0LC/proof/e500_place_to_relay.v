(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c6_to_m1_ucert d0_to_e12_ret e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e196_to_e205_collision e213_to_e220_choice e222_to_e364_carry e227_to_e610_mature e232_to_e493_land e26_to_e485_digits e30_to_e40_chk
 e354_to_e490_anchor e493_to_e497_balance e496_extra_to_relay e83_to_e89_tokj e89_to_e701_range.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e500_wipe.
Import Individual62 lin3r_rules lin3r_round lin3w_wipe lin3d27_death lin3c3_marker lin3e9_inv lin3e484_both lin3e484_pre lin3e13_turn lin3e486_front
 lin3e494_range lin3e494_front lin3e227_above lin3e205_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem saved_wipe ka i t l y r Y : 6<=ka -> 2*(2+t)+5<=i+2<=12*ka -> (2<=Y)%N ->
 3<=y ->
 underToken (two_in ka i l) (stripe ka i t) Y y r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) (Y-2)%N (savedRear y r)).
Proof.
 intros K [I J] B Size. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 assert (V:Forall (fun x=>(2<=x)%N) ((X::xs)++[Y])).
 { apply Forall_app. split;[exact D|constructor;[exact B|constructor]]. }
 unfold underToken. rewrite !lin3d27_death.CHr_ls.
 change (lin3w_wipe.CHr (two_in ka i l) ([2;y]++btoks (Y::stripe ka i t)) [Tp] r -[tm]->+ before_child ka (i+2) l (trail (each ka i t) (Y-2)%N (savedRear y r))).
 replace (Y::stripe ka i t) with (rev ((X::xs)++[Y])) by (rewrite rev_app_distr;reflexivity).
 assert (D0:Forall (le 2) [2;y]) by (repeat constructor;lia).
 apply (proj2 (strip_start ka i K J) l _ ([2;y]++btoks (rev ((X::xs)++[Y]))) [Tp] r
   (proj2 (Forall_app _ _ _) (conj D0 (btoks_ge2 _ (Forall_rev V)))) eq_refl).
 pose proof (e13_trail [2;y] X (xs++[Y]) [Tp] r D0 eq_refl V) as L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite lin3e205_turn.peel in L by exact Size.
 change ([S1]^^6) with mk6 in L.
 replace (y-2) with (N.to_nat (N.of_nat (y-2))) in L by lia.
 rewrite trail_strip,trail_join,Nat2N.id in L. exact L.
Qed.
End lin3e500_wipe.

Module lin3e500_place.
Import lin3e17_val lin3e35_cst lin3r_rules lin3r_round lin3e35_kap lin3e212_merge lin3e83_law lin3e12_place lin3s3_ret lin3e92_inv lin3e89_climb
 lin3e9_unit lin3e9_inv lin3e493_land lin3e494_front lin3e494_follow lin3e486_front lin3e494_place lin3e496_fund lin3e223_place lin3e223_token
 lin3e500_wipe lin3e227_above lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_saved ka a t X y l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> 3<=y ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 underToken (two_in ka a l) (stripe ka a t) X y r -[tm]->+
 placed ka i (S t) l w (savedRear y r).
Proof.
 intros H I J A Hy i w.
 destruct (lower_from_range ka i t X H I A) as (X0 & W & V).
 fold w in W,V. split;[exact W|]. split;[exact V|].
 pose proof (saved_wipe ka a t l y r X H I ltac:(lia) Hy) as Run.
 destruct (follow ka a t l (X-2)%N (savedRear y r) H I J ltac:(lia)) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 pose proof (proj1 (early_data ka i (2+t) H ltac:(lia) I)) as T.
 fold p z in T. pose proof (KR_K ka ltac:(lia)) as E. fold p in E.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold p. clear - V E T D X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) (savedRear y r)
    ltac:(unfold p,PK;lia) Pl) as Q.
 rewrite dts_train in Q by (unfold p,PK;lia).
 eapply progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe. unfold walkS,trainS. fold p.
 rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - T U;lia). exact Q.
Qed.
End lin3e500_place.

Module lin3e500_relay.
Import lin3r_rules lin3e20_zone lin3e213_pair lin3e220_merge lin3e494_front lin3e486_front lin3e222_guard lin3e222_child lin3e222_pair lin3e38_cyc
 lin3e223_cycle lin3e223_place lin3e223_token lin3e494_cycle lin3e496_relay lin3e500_place lin3e227_above lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem through_saved ka i t X y l r :
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 3<=y ->
 let j:=i+8 in let d:=S (S t) in let w:=produced ka j d in
 let R:=savedRear y r in let f:=cycleRear ka j d (lowerGap ka j d X) in
 (4100<=w /\ Z.of_nat w=cycleGap ka j (2+d)) /\
 (ccUK ka<=Z.of_nat f /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka f))%Z /\
 exists rho b, paidM ka (j+6) (S (S (2+d))) rho b /\
 underToken (four_pairs ka i l) (stripe ka (i+6) d) X y r -[tm]->+
 mergedM ka l (stripe ka (j+6) (S (S d))) w (olderGap ka f R) rho b.
Proof.
 intros H I J B T Hy j d w R f.
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_saved ka (i+6) d X y L r H
    ltac:(unfold d;lia) ltac:(unfold d;lia) T Hy) as (G & _ & Place).
 replace (i+6+2) with j in G,Place by (unfold j;lia).
 assert (F:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (early_cycle ka j d (lowerGap ka j d X) l R (upperP ka)
   H ltac:(unfold j,d;lia) ltac:(unfold j;lia) ltac:(unfold d;lia) F G)
    as (Charge & Y & rho & b & Cost & Go).
 split;[exact Charge|]. split;[exact Y|].
 exists rho,b. split;[exact Cost|].
 eapply progress_trans;[exact Place|exact Go].
Qed.
End lin3e500_relay.
