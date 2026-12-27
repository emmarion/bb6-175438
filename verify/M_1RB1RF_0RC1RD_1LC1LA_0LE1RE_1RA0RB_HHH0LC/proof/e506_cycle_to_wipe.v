(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym d0_to_e12_ret e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e213_to_e220_choice
 e213_to_e221_partial e222_to_e364_carry e232_to_e493_land e26_to_e485_digits e30_to_e40_chk e354_to_e490_anchor e35_to_e702_cancel
 e493_to_e497_balance e506_to_e508_land e83_to_e89_tokj e84_to_zq_form e89_to_e701_range.
From L3 Require lin3e506_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e506_follow.
Import Individual62 lin3r_rules lin3r_round lin3e35_kap lin3b1_jump lin3c3_marker lin3e83_law lin3e92_inv lin3e9_inv lin3e484_both lin3e484_pre
 lin3e9_unit lin3e20_asc lin3s3_ret lin3e493_land lin3e494_front lin3e506_land lin3e494_follow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lowerTrail ka i t :=
 forall j, 2<=j<=2+t -> lowerLand (PK ka) (Z.to_N (remT ka i j)).
Theorem full_follow ka i t l G r :
 6<=ka -> 2*(2+t)+5<=i+2<=12*ka -> lowerTrail ka (i+2) t -> (4096<=G)%N ->
 let a:=i+2 in let P:=PK ka in let z:=remT ka a (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 before_child ka a l (trail (each ka i t) G r) -[tm]->*
 Arr l (stripe ka a t) P s n (G-4) r.
Proof.
 revert G r. induction t as [|t IH];intros G r K I J H a P z s n;
 assert (HP:1<=P) by (unfold P,PK;lia).
 - change (2+0) with 2 in (value of z).
   destruct (early_data ka a 2 K ltac:(lia) ltac:(unfold a;lia)) as (T & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (proj2 (lower_iff (PK ka) _ HP) (J 2 ltac:(lia))) as D. fold a in D.
   fold z P in D.
   destruct (e9_child P HP _ D) as (B & _ & U & V & Run).
   rewrite Z2N.id in U,V by exact Z. rewrite <-(KR_KU _ HP) in U. fold s n in B,U,V,Run.
   split;[exact Z|]. split;[exact B|]. split;[lia|]. split;[exact V|].
   specialize (Run (ls l [2;Z.to_nat (amount ka a)]) G r H).
   replace (N.to_nat (Z.to_N z)) with (Z.to_nat z) in Run by lia.
   change (stripe ka a 0) with [Z.to_N (amount ka a)]. unfold Arr.
   change (btoks [Z.to_N (amount ka a)]) with [2;N.to_nat (Z.to_N (amount ka a))].
   replace (N.to_nat (Z.to_N (amount ka a))) with (Z.to_nat (amount ka a)) by lia.
   exact Run.
 - set (j:=2+t). set (x:=Z.to_N (tokJ ka i j)).
   destruct (old_token ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as [A X]. fold x in A,X.
   destruct (IH (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r) K ltac:(lia) ltac:(intros u T;apply J;lia) ltac:(lia))
     as (R & B & E & V & Run).
   fold a P j in R,B,E,V,Run.
   set (b:=exS P (Z.to_N (remT ka a j))) in *.
   set (c:=exN P (Z.to_N (remT ka a j))) in *.
   change (2+S t) with (S j) in (value of z).
   destruct (early_data ka a (S j) K ltac:(lia) ltac:(unfold a,j;lia)) as (_ & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (proj2 (lower_iff (PK ka) _ HP) (J (S j) ltac:(unfold j;lia))) as D. fold a in D.
   fold z P in D.
   pose proof (next_gap ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as Y. fold a P z in Y.
   assert (F:(x-2-4-bOf (S P) b)%N=Z.to_N z) by (clear - A P V Y a b j x z;lia).
   rewrite <-F in D.
   destruct (e9_unit P HP b c (x-2-4)%N G (ls l (btoks (stripe ka a t))) r B ltac:(lia) D H)
    as (S1 & _ & U & Q & Path).
   rewrite F in S1,U,Q,Path. rewrite Z2N.id in U,Q by exact Z.
   fold s n in S1,U,Q,Path. rewrite <-(KR_KU _ HP) in U.
   split;[exact Z|]. split;[exact S1|]. split;[(clear - A F P U V Y a b j n s x z;lia)|]. split;[exact Q|].
   rewrite extend_list,trail_join. eapply evstep_trans;[exact Run|].
   rewrite extend_stripe. unfold Arr. fold j.
   pose proof (proj1 (early_data ka a j K ltac:(unfold j;(clear;lia)) ltac:(unfold a,j;(clear - I;lia)))) as T. fold P in T.
   change (btoks (Z.to_N (tokJ ka a j)::stripe ka a t)) with
    ([2;N.to_nat (Z.to_N (tokJ ka a j))]++btoks (stripe ka a t)).
   rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka a j))) with (6+3*N.to_nat b+N.to_nat c) by lia.
   exact Path.
Qed.
End lin3e506_follow.

Module lin3e506_cycle.
Import lin3e17_val lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e83_law
 lin3s3_ret lin3e92_inv lin3e89_climb lin3e35_size lin3e9_unit lin3e9_inv lin3e220_merge lin3e220_choice lin3e221_place lin3e493_land lin3e494_front
 lin3e486_front lin3e221_full lin3e494_place lin3e494_step lin3e222_guard lin3e222_child lin3e222_pair lin3e222_five lin3e38_cyc lin3e223_cycle
 lin3e506_follow lin3e506_merge lin3e494_cycle lin3e12_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lowerPair ka i t :=
 lowerTrail ka i t /\ lowerMerge ka i (2+t).
Theorem full_stripe ka a t w l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> lowerPair ka (a+2) t -> 4100<=w ->
 let i:=a+2 in let j:=2+t in
 exists rho m, paidM ka i j rho m /\
 placed ka a t (two_in ka a l) w r -[tm]->+ mergedM ka l (stripe ka i t) w r rho m.
Proof.
 intros H I J W i j. destruct J as (J & M0).
 pose proof (hl_K ka ltac:(clear - H;lia)) as L.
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
 destruct (full_stripe ka a t w l r H I J ltac:(clear - A W;lia)) as (rho & m & M & Run).
 fold i j in M,Run.
 destruct (choose_merge ka i j rho m w l (stripe ka i t) 0 r M ltac:(lia)) as (Q & _ & _ & _ & T).
 destruct (T O) as (_ & X). split;[exact B|]. split;[apply carry_funds;(first [clear - K Y i j; lia | clear - K; lia | clear - Y i j; lia | lia])|].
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
 destruct (full_follow ka a t l G r H J B ltac:(unfold G,sufficient in *;(clear - M; lia))) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P. unfold G in P,Run.
 destruct (can_place ka i t m M Y) as (W & V). fold w in W,V.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 assert (Pl:placeB p s (N.of_nat (m+3)-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. unfold expense,fixedCost in V.
   fold p z in V. fold p. unfold sufficient in M. clear - D V M. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) r
    ltac:(unfold p,PK;(clear;lia)) Pl) as R.
 rewrite dts_train in R by (unfold p,PK;lia).
 assert (L:Z.of_N (6+3*s+k)=tokJ ka i (2+t)).
 { pose proof (proj1 (early_data ka i (2+t) H ltac:(clear;lia) ltac:(unfold i;(clear - J;lia)))) as T.
   fold z p in T. clear - U T. lia. }
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in Run by (clear;lia).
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
   ltac:((clear - I J; lia)) ltac:(replace (i+4+2) with (i+6) by (clear; lia);exact B2) A) as (rho & m & M & X).
 replace (i+4+2) with (i+6) in M,X by lia.
 replace (2+S (S t)) with (S (S (2+t))) in M by lia.
 split;[exact (conj A (placed_gap ka i t H I ltac:(lia)))|].
 split;[exact (conj D R)|]. exists rho,m. split;[exact M|].
 eapply progress_trans;[exact P|]. eapply progress_trans;[exact Q|exact X].
Qed.
End lin3e506_cycle.

Module lin3e506_wipe.
Import lin3e17_val lin3e35_cst lin3r_rules lin3r_round lin3w_episodes lin3c3_marker lin3e35_kap lin3e83_law lin3e12_place lin3e92_inv lin3e89_climb
 lin3e9_unit lin3e9_inv lin3e496_fund lin3e223_place lin3e223_token lin3e506_follow lin3e13_turn lin3e212_merge lin3s3_ret lin3e486_front
 lin3e493_land lin3e494_range lin3e494_front lin3e494_place lin3e484_both lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem stripe_hidden ka i t l G r Ke W0 r0 :
 6<=ka -> 2*(2+t)+5<=i+2<=12*ka ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0=[S0]^^(N.to_nat G) *> r ->
 lin3w_wipe.CHr (two_in ka i l) (Ke++btoks (stripe ka i t)) W0 r0 -[tm]->+
 lin3e484_pre.before_child ka (i+2) l (lin3e494_front.trail (each ka i t) G r).
Proof.
 intros K [I J] E F B. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 apply (proj2 (strip_start ka i K J) l _ (Ke++btoks (rev (X::xs))) W0 r0
   (proj2 (Forall_app _ _ _) (conj E (btoks_ge2 _ (Forall_rev D)))) F).
 pose proof (e13_trail Ke X xs W0 r0 E F D) as L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite B in L. change ([S1]^^6) with mk6 in L. rewrite trail_strip in L. exact L.
Qed.
Theorem place_under ka a t X l r Ke W0 r0 :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> lowerTrail ka (a+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0=[S0]^^(N.to_nat (X-2)) *> r ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 lin3w_wipe.CHr (two_in ka a l) (Ke++btoks (stripe ka a t)) W0 r0 -[tm]->+
 placed ka i (S t) l w r.
Proof.
 intros H I J A Hk Hw Hr i w.
 destruct (lower_from_range ka i t X H I A) as (X0 & W & V).
 fold w in W,V. split;[exact W|]. split;[exact V|].
 pose proof (stripe_hidden ka a t l (X-2)%N r Ke W0 r0 H I Hk Hw Hr) as Run.
 destruct (full_follow ka a t l (X-2)%N r H I J ltac:(lia)) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 pose proof (proj1 (early_data ka i (2+t) H ltac:(lia) I)) as T.
 fold p z in T. pose proof (KR_K ka ltac:(lia)) as E. fold p in E.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold p. clear - V E T D X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as Q.
 rewrite dts_train in Q by (unfold p,PK;lia).
 eapply progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe. unfold walkS,trainS. fold p.
 rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - T U;lia). exact Q.
Qed.
End lin3e506_wipe.
