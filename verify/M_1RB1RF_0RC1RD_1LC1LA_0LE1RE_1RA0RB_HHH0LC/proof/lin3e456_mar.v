From L3 Require Import e116_to_e208_marker e82_to_e456_cap.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e93_sweep.
Import lin3e116_abs lin3e140_dth lin3e196_num lin3e196_room lin3e196_train lin3e93_sweep lin3e456_cap lin3e456_land.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma retained_margin R X T g :
 100<=R -> (16*R)^2<=3*X<=2*(16*R)^2 ->
 0<=g<=(16*R)^2 ->
 15*T=15*R*(4*X+4-(2*(4*R)-2))+30*R-8*R^2-22 ->
 4*(16*R)^3<=64*T+152-g<=12*(16*R)^3.
Proof.
 intros A [B C] D E.
 pose proof (Z.mul_le_mono_nonneg_l _ _ R ltac:(lia) B) as L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ R ltac:(lia) C) as U.
 assert (F:R*100<=R*R) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (G:R*(R*100)<=R*(R*R)) by (apply Z.mul_le_mono_nonneg_l;lia).
 ring_simplify in L. ring_simplify in U. ring_simplify in E. ring_simplify in G.
 ring_simplify in F. destruct D as [D H]. ring_simplify in H. split;ring_simplify;lia.
Qed.
Theorem swept_margin m b : Nat.odd m=true ->
  4*scale m^3<=sweptI m b<=12*scale m^3.
Proof.
 intro O. pose proof (landing_sector m b O) as B.
 pose proof (gap_cap m b) as D. pose proof (train_room m b) as L.
 destruct (landing_bound m b O) as (A & _).
 assert (F:scale m=16*4^Z.of_nat (S (shortP m))).
 { rewrite <-scale_q. replace (Z.of_nat (S (qS m))) with (2+Z.of_nat (S (shortP m))) by (unfold qS,shortP;lia).
   rewrite Z.pow_add_r by lia. reflexivity. }
 rewrite F in A,B,D |- *. unfold sweptI.
 apply (retained_margin _ (lin3e196_num.landing m b)); [apply Z.le_trans with (4^4);[vm_compute;discriminate|apply Z.pow_le_mono_r;unfold shortP;lia]|exact B|lia|].
 rewrite trv_closed. unfold I1of.
 rewrite (Nat2Z.inj_succ (S (shortP m))), Z.pow_succ_r by lia.
 replace 16 with (4^2) by reflexivity.
 rewrite <- (Z.pow_mul_r 4 2) by lia. rewrite (Z.mul_comm 2 (Z.of_nat (S (shortP m)))).
 rewrite Z.pow_mul_r by lia. reflexivity.
Qed.
Definition sweep_size m := (3 + (S (shortP m) + S (sizeC m)))%nat.
Lemma sweep_volume m : 4*p4 (sweep_size m)=16*scale m^3.
Proof.
 rewrite p4_eq,<-scale_q,<-Z.pow_mul_r by lia.
 replace (Z.of_nat (sweep_size m)) with (1+Z.of_nat (S (qS m))*3)
   by (unfold sweep_size,qS,shortP,sizeC;lia).
 rewrite Z.pow_add_r by lia. ring.
Qed.
