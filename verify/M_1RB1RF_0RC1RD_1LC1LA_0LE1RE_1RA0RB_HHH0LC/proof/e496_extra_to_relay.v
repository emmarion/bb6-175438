(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym d0_to_e12_ret e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e213_to_e220_choice
 e222_to_e364_carry e232_to_e493_land e26_to_e485_digits e30_to_e40_chk e354_to_e490_anchor e493_to_e497_balance e83_to_e89_tokj e89_to_e701_range.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e496_extra.
Import Individual62 lin3r_rules lin3r_round lin3w_episodes lin3c3_marker lin3e9_inv lin3e484_both lin3e484_pre lin3e13_turn lin3e212_merge
 lin3e486_front lin3e494_range lin3e494_front.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem extra_wipe ka i t l G r Y : 6<=ka -> 2*(2+t)+5<=i+2<=12*ka -> (2<=Y)%N ->
 walkS (two_in ka i l) (Y::stripe ka i t) (G+2) r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) (Y-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r)).
Proof.
 intros K [I J] B. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 assert (V:Forall (fun x=>(2<=x)%N) ((X::xs)++[Y])).
 { apply Forall_app. split;[exact D|constructor;[exact B|constructor]]. }
 replace (Y::stripe ka i t) with (rev ((X::xs)++[Y])) by (rewrite rev_app_distr;reflexivity).
 rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)).
 apply (proj2 (strip_start ka i K J) l _ (btoks (rev ((X::xs)++[Y]))) (repeat Tp (S (N.to_nat G))) r
   (btoks_ge2 _ (Forall_rev V)) eq_refl).
 pose proof (e13_trail [] X (xs++[Y]) (repeat Tp (S (N.to_nat G))) r (Forall_nil _) eq_refl V) as L.
 change (lin3w_episodes.fw [] ?w) with w in L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite rs_tl0_rep in L.
 change ([S1]^^6) with mk6 in L. rewrite trail_strip,trail_join in L. exact L.
Qed.
End lin3e496_extra.

Module lin3e496_place.
Import lin3e17_val lin3e35_cst lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e212_merge lin3e83_law lin3e12_place lin3s3_ret lin3e92_inv
 lin3e89_climb lin3e9_unit lin3e9_inv lin3e493_land lin3e494_front lin3e494_follow lin3e486_front lin3e494_place lin3e496_extra lin3e496_fund
 lin3e223_lower lin3e223_place lin3e223_token lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_token ka a t X y l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 upperWalk ka (two_in ka a l) (stripe ka a t) X y r -[tm]->+
 placed ka i (S t) l w (nextRear ka y r).
Proof.
 intros H I J A i w.
 destruct (lower_from_range ka i t X H I A) as (X0 & W & V).
 fold w in W,V. split;[exact W|]. split;[exact V|].
 set (G:=N.of_nat (6*Lp (upperP ka))). set (R:=trainS (upperP ka) (N.of_nat y) r).
 pose proof (extra_wipe ka a t l G R X H I ltac:(lia)) as Run.
 unfold G in Run. rewrite Nat2N.id in Run.
 replace (N.of_nat (6*Lp (upperP ka))+2)%N with (N.of_nat (6*Lp (upperP ka)+2)) in Run by lia.
 destruct (follow ka a t l (X-2)%N (nextRear ka y r) H I J ltac:(lia)) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 pose proof (proj1 (early_data ka i (2+t) H ltac:(lia) I)) as T.
 fold p z in T. pose proof (KR_K ka ltac:(lia)) as E. fold p in E.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold p. clear - V E T D X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) (nextRear ka y r)
    ltac:(unfold p,PK;lia) Pl) as Q.
 rewrite dts_train in Q by (unfold p,PK;lia).
 eapply progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe. unfold walkS,trainS. fold p.
 rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - T U;lia). exact Q.
Qed.
End lin3e496_place.

Module lin3e496_relay.
Import lin3r_rules lin3e20_zone lin3e213_pair lin3e92_inv lin3e220_merge lin3e494_front lin3e486_front lin3e222_guard lin3e222_child lin3e222_pair
 lin3e38_cyc lin3e496_fund lin3e223_lower lin3e223_place lin3e223_token lin3e223_return lin3e223_eight lin3e492_band lin3e496_place lin3e494_cycle
 lin3e224_rear lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition four_pairs ka i l :=
 let j:=i+8 in two_in ka (i+6) (two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
Theorem through_relay ka i t s m g l r z :
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 carryData ka i t s m ->
 upperP ka+5<=z -> (p4 z<=2*Z.of_nat (afterChild ka g))%Z ->
 let j:=i+8 in let d:=S (S t) in let w:=produced ka j d in
 let y:=upperRemainder ka s g in let R:=nextRear ka y r in let f:=newGap ka j d s m in
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka j (2+d)) /\
 (ccUK ka<=Z.of_nat f /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka f))%Z /\
 exists rho b, paidM ka (j+6) (S (S (2+d))) rho b /\
 ascent ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r -[tm]->+
 mergedM ka l (stripe ka (j+6) (S (S d))) w (olderGap ka f R) rho b.
Proof.
 intros H I J B C D Paid j d w y R f. assert (K:3<=ka) by lia.
 pose proof (placed_gap ka i t H ltac:(lia) ltac:(lia)) as E.
 pose proof (proj2 (cycle_bounds ka i (2+t) _ H ltac:(lia)
    ltac:(unfold expOK;lia) ltac:(lia) E)) as U.
 pose proof (proj1 (upper_from_bound _ _ _ _ _ _ K U C)) as T.
 destruct (place_upper ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r z
    K (proj1 C) D Paid) as (A & P & Q).
 fold (upperRemainder ka s g) in A,P,Q. fold y in A,P,Q.
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_token ka (i+6) d (bigToken s m) y L r H
    ltac:(unfold d;lia) ltac:(unfold d;lia) T) as (G & _ & Place).
 replace (i+6+2) with j in G,Place by (unfold j;lia).
 assert (F:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (early_cycle ka j d (upperReturn ka j d s m) l R (upperP ka)
   H ltac:(unfold j,d;lia) ltac:(unfold j;lia) ltac:(unfold d;lia) F G)
    as (X & Y & rho & b & Cost & Go).
 split;[exact (conj A P)|]. split;[exact X|]. split;[exact Y|].
 exists rho,b. split;[exact Cost|].
 eapply progress_trans;[exact Q|]. eapply progress_trans;[exact Place|exact Go].
Qed.
End lin3e496_relay.
