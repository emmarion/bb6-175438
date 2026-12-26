From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3r13_psi lin3e9_unit lin3e9_inv lin3e16_child lin3e20_carry lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e243_place lin3e229_hit lin3e28_cert lin3e244_cap lin3e245_last lin3e245_test lin3e230_cost lin3e230_enter lin3e245_cross lin3e245_fund lin3e28_carry lin3e17_valb.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourthSize ka := S (Pnx (front3 ka)).
Definition fired4 ka x g rho m s2 inc :=
 let P:=front3 ka in let c:=(2*P+3)%nat in let q:=fourthSize ka in
 (s2<=2*LpN q)%N /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 15*psi (FO q tE) s2=CD P-30*FF c*(height3 ka x-(Z.of_N g-4)) /\
 3*(Z.of_N inc+cO q s2)=3*cE (S c) rho+3*(Z.of_N g-4)+2*FF c+12*Z.of_nat c+55.
Definition measured4 ka x g rho m s inc :=
 fired4 ka x g rho m s inc /\ psi (FE (even4 ka) tE) rho=height3 ka x.
Theorem fire_measured4 ka k d rs g gf s n G y :
 let st:lst:=(rs,topSix ka,Some g,Some gf) in let P:=front3 ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 aligned3 ka d st -> fits3 ka d st -> passes3 ka k d st -> funded3 ka y st ->
 exists Bs rho m s2 inc,
 labels3 ka d rs s n Bs /\ ge2 Bs /\
 measured4 ka (frontLast ka d st) g rho m s2 inc /\
 Z.of_nat y<=2*thirdGap P gf /\
 forall l Rt, upAt P l s n G (denZ P (zone3 ka st) Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+m)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros st P K T E H A (Y0 & Y5 & W) (D & U & B).
 destruct (front_trail ka d rs g gf s n G K T E H A)
   as (Bs & a & b & rho & m & X & M & Z0 & O & J).
 destruct H as ([_ [_ Hg]] & _).
 destruct (mergeB_ok (S P) a b _ _ _ rho m 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 set (c:=(2*P+3)%nat). set (q:=fourthSize ka).
 assert (Q:even4 ka=S c) by (unfold even4,c,P;lia).
 assert (Q':(2*c+3)%nat=q) by (unfold q,fourthSize,c,P,Pnx;lia).
 assert (G4:Z.of_N (g-4)=Z.of_N g-4) by (clear - Hg;lia).
 set (x:=frontLast ka d st).
 assert (C:certC c rho (g-4) (ka+7) (ka+8) k=true).
 { apply (certC_intro c (even4 ka) rho (g-4) (hitValue P x (Z.of_N g)) _ _ _
     Q ltac:(unfold c;lia) I ltac:(clear - Hg;lia));[|exact Y0|exact Y5|exact W].
   rewrite J,G4. reflexivity. }
 destruct (certC_dec _ _ _ _ _ _ D C) as (ct & s2 & inc & HC & T2).
 fold P c in HC,T2. rewrite Q' in HC,T2.
 destruct (e20_carry_value _ _ _ _ _ _ _ _ _ HC T2) as (V & L).
 rewrite <- Q,J,G4 in V. rewrite G4 in L.
 exists Bs,rho,m,s2,inc. split;[exact Z0|]. split;[exact (proj1 X)|]. split.
 - split;[|exact J]. split;[exact T2|]. split;[exact O|]. split.
   + change (Z.of_nat 4) with 4 in V. rewrite Z.sub_diag,Z.mul_0_r,Z.sub_0_r in V. exact V.
   + change (Z.of_nat 4) with 4 in L. refine (eq_trans L _). unfold c,P. ring.
 - split;[exact B|]. rewrite Q in M.
   exact (enter_child P s n G _ g gf Bs a b _ rho m ct s2 inc
      ltac:(pose proof (proj1 (lvg3_K ka K)) as H0;exact (Nat.le_trans 1 2 _ ltac:(lia) H0))
      X M Hg HC ltac:(unfold thirdGap in B |- *;fold P in B;clear - B;lia) U).
Qed.
