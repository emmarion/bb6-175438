From BusyCoq Require TM.
From L3 Require lin3d31_orbit lin3e17_law lin3e197_dash.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e212_merge lin3e201_apply lin3e216_room lin3e218_return lin3e12_place lin3s3_ret lin3e219_path lin3e9_unit lin3e9_inv lin3e222_guard lin3e222_child lin3e221_loop lin3e38_sz lin3e16_turn lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperP ka := Pnx (PK ka).
Lemma upperSize ka : above ka = S (upperP ka).
Proof. unfold above,childWidth,upperP,Pnx. lia. Qed.
Lemma deep_upper n : (upperP (level n)+5<=depth n)%nat.
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _).
 unfold lin3e197_dash.wide in E. rewrite depth_formula. unfold upperP,Pnx,PK,level. lia.
Qed.
Definition upperCost p s :=
 Z.of_N (bOf (S p) s)+(8*Z.of_N (LpN p)-3*Z.of_nat p-4).
Lemma expense_limit p s : RegSz p -> (s<=2*LpN (S p))%N ->
 0<=8*Z.of_N (LpN p)-3*Z.of_nat p-4 /\ upperCost p s<=48*p4 p.
Proof.
 intros K S1. pose proof (proj1 K).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as A.
 pose proof (L_A p K) as L. rewrite <-p4_eq in A,L.
 pose proof (lin3e17_law.LpN_Z (S p)) as R. rewrite <-p4_eq,!fourS in R.
 unfold upperCost. rewrite (bOf_psi _ _ S1), uE_zero,(cQ_R p K),(psiO_R p K).
 unfold psi. lia.
Qed.
Definition gapUpper p s G := Z.to_nat (Z.of_nat G-upperCost p s).
Lemma enough_upper p s G z :
 RegSz p -> (s<=2*LpN (S p))%N -> (p+5<=z)%nat -> p4 z<=2*Z.of_nat G ->
 let y:=gapUpper p s G in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat G-upperCost p s /\
 placeB p s (N.of_nat G)=Some (N.of_nat y).
Proof.
 intros K S1 Q T y. destruct (expense_limit p s K S1) as (U & C).
 pose proof (compare_p4 (S (S (S (S (S p))))) z ltac:(lia)) as Y.
 rewrite !fourS in Y. pose proof (four_pos z).
 assert (E:Z.of_nat y=Z.of_nat G-upperCost p s) by (unfold y,gapUpper;lia).
 split;[lia|]. split;[exact E|].
 unfold upperCost in E. unfold placeB.
 rewrite (proj2 (N.leb_le _ _) S1),(proj2 (N.leb_le (bOf (S p) s) (N.of_nat G)) ltac:(lia)).
 cbn [andb]. cbv zeta. rewrite (UoN_R p K),(KdC_R p K).
 rewrite (proj2 (Z.leb_le _ _)) by lia. f_equal. lia.
Qed.
Definition bigToken s n := (6+3*s+n)%N.
Definition upperWalk ka l Xs X y r :=
 let p:=upperP ka in
 walkS l (X::Xs) (N.of_nat (6*Lp p+2)) (trainS p (N.of_nat y) r).
Theorem place_upper ka l Xs s n g r z :
 (3<=ka)%nat -> (s<=2*LpN (above ka))%N -> (upperP ka+5<=z)%nat ->
 p4 z<=2*Z.of_nat (afterChild ka g) ->
 let y:=gapUpper (upperP ka) s (afterChild ka g) in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s /\
 ascent ka l Xs s n g r -[tm]->+ upperWalk ka l Xs (bigToken s n) y r.
Proof.
 intros K S1 D G y. rewrite upperSize in S1.
 pose proof (regP2 ka K) as H. fold (upperP ka) in H.
 destruct (enough_upper _ _ _ _ H S1 D G) as (Y & B & P).
 split;[exact Y|]. split;[exact B|].
 pose proof (proj1 H) as T.
 pose proof (e12_placeB (upperP ka) s n _ _ (ls l (btoks Xs)) r ltac:(lia) P) as R.
 rewrite !Nat2N.id, dts_train, lin3d31_orbit.phiO_N in R by lia.
 unfold ascent,upperWalk,walkS,trainS. rewrite upperSize,!Nat2N.id.
 cbn [btoks flat_map]. rewrite ls_app3. unfold bigToken.
 replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
 exact R.
Qed.
