From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e17_law lin3c3_marker lin3e12_place lin3e38_lvk lin3e203_ret lin3e209_supply lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e89_climb lin3e115_entry lin3e211_gate lin3e212_merge lin3e83_law lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma place_cost ka a : (3<=ka)%nat ->
 C0K ka a + 4100 <= power (2*P0K ka+3).
Proof.
 intro H. pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (P0K ka+2) ltac:(lia)) as T.
 rewrite <- (fZ_pow ka H) in T.
 assert (L:-fZ ka<=KzK ka a) by (unfold KzK,gZ,dZK,pZ;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) ltac:(lia) L) as M.
 rewrite Z.mul_opp_r in M.
 assert (S1:fZ ka * fZ ka=4^Z.of_nat (2*P0K ka+4)).
 { rewrite (fZ_pow ka H),<-Z.pow_add_r by lia. f_equal. lia. }
 assert (S2:power (2*P0K ka+3) = 16*(fZ ka*fZ ka)).
 { unfold power. rewrite S1. change 16 with (4^2). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (F:fZ ka<=fZ ka*fZ ka).
 { replace (fZ ka) with (fZ ka*1) at 1 by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 pose proof (lin3e17_law.LpN_Z (PK ka)) as K.
 replace (S (PK ka)) with (2*P0K ka+3)%nat in K by (unfold PK;lia).
 assert (E:4^Z.of_nat (2*P0K ka+3)<=4^Z.of_nat (2*P0K ka+4)) by (apply Z.pow_le_mono_r;lia).
 unfold C0K,bA15,pZ. lia.
Qed.
Definition tailgap ka a v := Z.to_nat (Z.of_nat v - 2 - roomK ka a - C0K ka a).
Definition unitA ka a v l R :=
 walkS l [Z.to_N (tok1 ka (i0K ka+a))] (N.of_nat (6*Lp (PK ka)+2))
  (trainS (PK ka) (N.of_nat (tailgap ka a v)) (mk6 *> R)).
Theorem place ka nn a v :
 (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 EntryOKb ka a = true ->
 p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))) ->
 (4100<=tailgap ka a v<=v)%nat /\
 forall l R, atNext ka a v l R -[tm]->+ unitA ka a v l R.
Proof.
 intros H J A B [V U].
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (low_room ka nn a H J A).
 pose proof (large_token (P0K ka) v ltac:(lia) V).
 pose proof (place_cost ka a H) as M.
 destruct (expenses _ _ B) as [E D].
 assert (F:4100<=Z.of_nat v-2-roomK ka a-C0K ka a) by lia.
 split; [unfold tailgap;lia|].
 intros l R. destruct (arr_vals ka nn a H J A) as (s & n & Es & En & W & P & T).
 assert (G:Z.of_nat (gapNext ka a v)=Z.of_nat v-2-roomK ka a).
 { unfold gapNext. unfold EntryOKb in B. rewrite !Bool.andb_true_iff,!Z.leb_le in B.
   assert (0<=C0K ka a) by tauto. lia. }
 assert (C:Z.of_nat (gapNext ka a v)=C0K ka a+Z.of_nat (tailgap ka a v)) by (unfold tailgap;lia).
 assert (L:placeB (PK ka) s (N.of_nat (gapNext ka a v)) = Some (N.of_nat (tailgap ka a v))).
 { apply placeB_K;[exact H|exact W|]. unfold C0K in C.
   pose proof (Z.div_mod (bA15 ka a) 15 ltac:(lia)). lia. }
 pose proof (e12_placeB (PK ka) s n _ _ l (mk6 *> R) ltac:(unfold PK;lia) L) as Q.
 rewrite Nat2N.id, dts_train in Q by (unfold PK;lia).
 unfold atNext,unitA,walkS,trainS. rewrite Nat2N.id,Es,En.
 replace (2*P0K ka+3)%nat with (S (PK ka)) by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) by lia.
 cbn [btoks flat_map app].
 replace (N.to_nat (Z.to_N (tok1 ka (i0K ka + a)))) with (6 + 3*N.to_nat s + N.to_nat n)%nat by (rewrite <-T;lia).
 exact Q.
Qed.
