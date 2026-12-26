From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d25_window lin3s6_kd.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e35_cst.
Import ListNotations.
From L3 Require Import lin3e196_born lin3c3_marker lin3e36_resK lin3e89_pop lin3e210_pair lin3e12_place lin3e213_train lin3e360_gap lin3e360_pair lin3e89_climb lin3e115_entry lin3e360_price lin3e9_unit lin3e360_head lin3e83_law lin3e108_end lin3s3_fdesc lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition freshAt ka a l g R :=
 cfgR (ls l [2;Z.to_nat (tok1 ka (i0K ka+a))]) 2
  (lin3k_phi.enc (phiO (PK ka) (2*Lp (PK ka)-2)))
  (tc t1 *> [S0]^^g *> mk6 *> R).
Theorem one_paid ka nn i a c y :
 3<=ka -> S i<=i0K ka -> i+2=i0K ka+a ->
 fitsK ka nn -> a+2<=nn -> birth_cost (P0K ka) c -> c<=4 ->
 Z.of_nat y=sentE ka i c ->
 (Z.of_nat (gapNext ka a y)=sentE ka i c-2-roomK ka a)%Z ->
 exists g, Z.of_nat g=creditA ka i a c /\
 (25000*p4 (P0K ka)<=Z.of_nat g /\
   p4 (baseE ka)<=4*(UKg (PK ka)-Z.of_nat g))%Z /\
 placeB (PK ka) (Z.to_N (sA ka a)) (N.of_nat (gapNext ka a y))=None /\
 forall l R, atNext ka a y l R -[tm]->* freshAt ka a l g R.
Proof.
 intros H J I F A B C Y Gap.
 pose proof (first_paid _ _ _ _ _ H J I F A C) as L.
 pose proof (no_full_place _ _ _ _ _ _ H J F A B Y) as U.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & P & T).
 pose proof (four_pos (P0K ka)). pose proof (four_pos (baseE ka)).
 set (G:=N.of_nat (gapNext ka a y)).
 set (cost:=bOf (S (PK ka)) s) in *.
 assert (D:(cost<=G)%N) by (unfold G;unfold creditA in L;lia).
 set (g:=N.to_nat (G-cost)).
 assert (E:Z.of_nat g=creditA ka i a c) by (unfold g,G,creditA;unfold G in D;lia).
 assert (K:(p4 (baseE ka)<=4*(UKg (PK ka)-Z.of_nat g))%Z).
 { rewrite UKg_C, (UoP_K _ H),(KdP_K _ H). unfold C0K in U. unfold creditA in E. lia. }
 exists g. split;[exact E|]. split;[split;[lia|exact K]|].
 split.
 - unfold placeB. rewrite Es,N2Z.id. fold G cost.
   rewrite (proj2 (N.leb_le _ _) W),(proj2 (N.leb_le _ _) D). cbn [andb].
   rewrite UKg_C in K. unfold g in K.
   destruct (0 <=? Z.of_N (G-cost)-lin3d25_window.UoN (PK ka)-lin3s6_kd.KdC (PK ka))%Z eqn:Eq;[apply Z.leb_le in Eq;lia|reflexivity].
 - intros l R. unfold atNext,freshAt.
   rewrite Es,En,<-T.
   replace (2*P0K ka+3) with (S (PK ka)) by (unfold PK;lia).
   replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) by lia.
   replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) by lia.
   replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
   pose proof (flevel_bOf (S (PK ka)) s G ltac:(unfold PK;lia) D) as Step.
   pose proof (proj2 (flevel_spec (S (PK ka)) t1 s G cost l (N.to_nat n) (mk6 *> R) (or_intror eq_refl)
     ltac:(unfold PK;lia) W Step)) as Run.
   replace (S (PK ka)-1) with (PK ka) in Run by lia.
   unfold G in Run. rewrite Nat2N.id in Run. exact Run.
Qed.
