From BusyCoq Require TM.
From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e203_parent lin3e216_five lin3e216_room lin3e218_return lin3e92_crossz lin3e83_law lin3e219_cost lin3e12_place lin3s3_ret lin3e37_lean lin3e92_inv lin3e89_climb lin3e35_size lin3e9_unit lin3e9_inv lin3e220_merge lin3e220_choice lin3e221_blocks lin3e221_cross lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fixedCost ka :=
 KR (PK ka)+(8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4).
Definition expense ka i t := fixedCost ka-4*remT ka i (2+t).
Definition gapAfter ka i t m := Z.to_nat (Z.of_nat m-1-expense ka i t).
Definition sufficient ka m :=
 4096<=Z.of_nat m /\ fixedCost ka+4101<=Z.of_nat m.
Lemma carry_funds ka i j :
 (3<=ka)%nat -> 0<=remT ka i j -> sufficient ka (countM ka i j).
Proof.
 intros K T. pose proof (hb2_K ka K) as H.
 change (KKv ka + Z.max 0 (UKKv ka) + 4200 <= OGK ka) in H.
 pose proof (OG_K ka K) as L.
 assert (Y:UKKv ka=8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4)
    by (rewrite (UoP_K ka K),(KdP_K ka K);lia).
 assert (A:0<=(128*4^Z.of_nat (PK ka)+1)*remT ka i j).
 { apply Z.mul_nonneg_nonneg;[pose proof (four_pos (PK ka)) as U;rewrite p4_eq in U;lia|exact T]. }
 assert (B:4100<=OGK ka).
 { pose proof (PZ ka K). pose proof (lZ ka K).
   pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;lia)).
   assert (C:100<=4^Z.of_nat (PK ka)) by (unfold PK in *;lia). clear - L C. nia. }
 unfold sufficient,countM,gainM,fixedCost. lia.
Qed.
Lemma train_funds n m :
 let ka:=(S (S n)+2)%nat in
 3*p4 (depth n)<=Z.of_nat m -> sufficient ka m.
Proof.
 intros ka M. pose proof (kr_max ka ltac:(unfold ka;lia)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U.
 pose proof (compare_p4 (S (S (S (PK ka)))) (depth n)
   ltac:(unfold depth,height,sizeM,PEof,ka;lia)) as C.
 rewrite !fourS in C.
 pose proof (compare_p4 6 (depth n) ltac:(unfold depth,sizeV;lia)) as T.
 change (p4 6) with 4096 in T.
 unfold sufficient,fixedCost. lia.
Qed.
Lemma can_place ka i t m :
 sufficient ka m -> 0<=remT ka i (2+t) ->
 let w:=gapAfter ka i t m in
 (4100<=w)%nat /\ Z.of_nat m-1=expense ka i t+Z.of_nat w.
Proof. unfold sufficient,gapAfter,expense. intros. cbv zeta. lia. Qed.
Local Open Scope nat_scope.
Inductive Phase := Returned (m:nat) | Placed (w:nat).
Definition validPhase ka phase :=
 match phase with Returned m=>sufficient ka m | Placed w=>4100<=w end.
Definition walking ka b t phase l r :=
 let Xs:=blocks ka (i4K ka b) t in
 match phase with
 | Returned m=>walkS l Xs (N.of_nat (5+m)) r
 | Placed w=>walkS l Xs (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r)
 end.
Definition pairState ka b t phase l r c :=
 token_floor ka (i4K ka b) t /\ validPhase ka phase /\ c=walking ka b t phase l r.
Theorem placement ka nn b t m l r c :
 3<=ka -> fitsK ka nn -> b+4<=nn -> enables ka (i6K ka b) t ->
 pairState ka b t (Returned m) (two_more ka b l) r c ->
 let i:=i6K ka b in let w:=gapAfter ka i t m in
 (Z.of_nat m-1=expense ka i t+Z.of_nat w)%Z /\
 exists c', c -[tm]->+ c' /\ pairState ka (b+2) (S t) (Placed w) l r c'.
Proof.
 intros K F J E (A & M & ->) i w. change (sufficient ka m) in M.
 destruct (cross_all ka nn b t l r (N.of_nat (m+3)) K F J A E
   ltac:(unfold sufficient in M;lia)) as (Y & S1 & U & D & P).
 fold i in Y,U,D,P,S1. destruct (can_place _ _ _ _ M Y) as (W & V). fold w in W,V.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 assert (Pl:placeB p s (N.of_nat (m+3)-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. unfold expense,fixedCost in V.
   fold p z in V. fold p. unfold sufficient in M. clear - D V M. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (blocks ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as R.
 rewrite dts_train in R by (unfold p,PK;lia).
 assert (L:Z.of_N (6+3*s+k)=tokJ ka i (2+t)).
 { destruct E as (H & _). fold i in H.
   pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as T.
   fold z p in T. clear - U T. lia. }
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in P by lia.
 split;[exact V|]. exists (walking ka (b+2) (S t) (Placed w) l r).
 split;[|exact (conj (floor_out _ _ _ _ K F J E) (conj W eq_refl))].
 eapply progress_trans;[exact P|].
 unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
 unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - L;lia). exact R.
Qed.
