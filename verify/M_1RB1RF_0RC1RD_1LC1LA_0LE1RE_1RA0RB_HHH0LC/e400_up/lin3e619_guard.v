From L3 Require lin3e20_zone lin3e229_hit lin3e230_cost lin3e261_birth lin3e271_full lin3e41_tow lin3e42_fast lin3e525_tick lin3e537_cross lin3e561_cash lin3e582_route lin3e619_balance lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e525_tick lin3e537_cross lin3e582_route lin3e561_cash lin3e93_sweep lin3e261_birth lin3e271_full.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
From L3 Require Import lin3e619_balance.
Local Open Scope nat_scope.
Local Opaque savedWord train_cost mergeFee.
Local Open Scope Z_scope.
Lemma pair_hit d x y z :
 RegA (dP d) -> loneAdmission d x -> budgeted d y [] ->
 hitValue (dP d) z (Z.of_N (train_cost (dP d) x y))=hitY (dP d) x y z.
Proof.
 intros R A B. pose proof (proj1 (proj2 (lone_range _ _ A))) as X.
 assert (Y:0<=y) by exact (credited _ _ _ B).
 rewrite (train_price _ _ _ (proj1 B) X Y). exact (hit_closed _ _ _ _ (proj1 R)).
Qed.
Definition hitReady P h :=
 0<=h /\ 2*h<=5*4^Z.of_nat (2*S P+2) /\ childReady (2*S P+2) h.
Lemma pair_route d x y z :
 RegA (dP d) -> loneAdmission d x -> budgeted d y [] ->
 (route (dP d) z (train_cost (dP d) x y) <-> hitReady (dP d) (hitY (dP d) x y z)).
Proof.
 intros R A B. unfold route. rewrite (pair_hit _ _ _ _ R A B). reflexivity.
Qed.
Definition shortInterval P x u :=
 mergeFee P x<=u /\ 2*u<2*mergeFee P x+p4 (S (Pnx P)).
Lemma interval_exact d x u :
 seedRoom d u -> loneAdmission d x ->
 let h:=thirdGap (dP d) (savedWord (dP d) x u) in
 (0<=h /\ 2*h<p4 (S (Pnx (dP d))) <-> shortInterval (dP d) x u).
Proof.
 intros S0 A. rewrite (merge_balance _ _ _ S0 A). unfold shortInterval. lia.
Qed.
