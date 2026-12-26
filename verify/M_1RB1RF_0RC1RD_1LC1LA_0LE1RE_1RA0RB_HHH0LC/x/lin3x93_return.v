From L3 Require lin3e582_route lin3e769_ready.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e27_merge lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e34_tr lin3e227_room lin3e229_hit lin3e237_value lin3e42_fast lin3e257_div lin3e16_child lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep lin3e274_return.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma big_q q : (20<=q)%nat -> 1000*(Z.of_nat q+2)<=4^Z.of_nat q.
Proof.
 intro H. pose proof (lin3e38_lvk.p4_lin (q-10) ltac:(lia)) as E.
 replace (Z.of_nat q) with (Z.of_nat (q-10)+10) at 2 by lia.
 rewrite Z.pow_add_r by lia. change (4^10) with 1048576. lia.
Qed.
Lemma psi_lower23 P a :
 (976<=P)%nat -> 0<=a ->
 8*(a+(4*Z.of_nat (2*S P+2)+8))+8<=23*p4 (2*S P+2) ->
 p4 (S (Pnx P))<=lin3e27_law.CD P-30*FF (2*P+3)*a.
Proof.
 intros H A0 B. unfold lin3e27_law.CD,FF.
 rewrite !p4_eq in *.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,Nat2Z.inj_add,!Z.pow_succ_r,Z.pow_add_r by lia.
 assert (H0:Z.of_nat (2*P+3)+3=Z.of_nat q+2) by (unfold q;lia).
 rewrite H0.
 assert (Q:(20<=q)%nat) by (unfold q;lia).
 pose proof (big_q q Q) as Lq.
 set (x:=4^Z.of_nat q) in *.
 assert (L:8*a<=23*x) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) L).
 assert (X0:0<=x) by lia.
 nia.
Qed.
Lemma price_floor23 P x g : RegA P ->
 0<=hitValue P x (Z.of_N g)-(4*Z.of_nat (2*S P+2)+8) ->
 8*hitValue P x (Z.of_N g)+8<=23*4^Z.of_nat (2*S P+2) ->
 p4 (S (Pnx P))<=price3 P x g.
Proof.
 intros ((J & _) & _) A0 L. unfold hitValue in A0,L. unfold price3.
 refine (psi_lower23 P (128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)) J _ _);[lia|rewrite p4_eq;lia].
Qed.
Lemma next_scale16 P :
 65536*(p4 P*p4 P)<=p4 (S (Pnx P)).
Proof.
 assert (L:(P+P+8<=S (Pnx P))%nat) by (unfold Pnx;lia).
 pose proof (compare_p4 _ _ L) as V. rewrite !p4plus in V.
 change (p4 8) with 65536 in V. lia.
Qed.
Theorem return_reserve23 P M x g :
 RegA P -> 4*M<=4^Z.of_nat P -> 0<=x ->
 0<=hitValue P x (Z.of_N g)-(4*Z.of_nat (2*S P+2)+8) ->
 8*hitValue P x (Z.of_N g)+8<=23*4^Z.of_nat (2*S P+2) ->
 2<=token P x g /\ B0of P M<=token P x g-2.
Proof.
 intros R B H A0 U.
 pose proof (price_floor23 _ _ _ R A0 U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (next_scale16 P) as S0. pose proof (four_pos P) as D.
 assert (D2:0<p4 P*p4 P) by nia.
 assert (A:2<=token P x g) by lia. split;[exact A|].
 rewrite <- (Z2N.id (token P x g-2) ltac:(lia)).
 apply large_B0;[exact R|exact B|]. rewrite Z2N.id by lia. lia.
Qed.
Definition route23 P x g :=
 let n:=(2*S P+2)%nat in let y:=hitValue P x (Z.of_N g) in
 4*Z.of_nat n+8<=y /\ 8*y+8<=23*4^Z.of_nat n /\ lin3e582_route.childReady n y.
Lemma route23_reserve P M x g : RegA P -> 4*M<=4^Z.of_nat P -> 0<=x -> route23 P x g ->
 2<=token P x g /\ B0of P M<=token P x g-2.
Proof. intros R B H (L & U & _). exact (return_reserve23 P M x g R B H ltac:(lia) U). Qed.
Lemma route23_ready P x g : route23 P x g -> lin3e769_ready.slotReady P x g.
Proof. intros (_ & _ & W). exact W. Qed.
