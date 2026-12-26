From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e230_cost lin3e38_sz lin3e42_fast lin3e20_zone lin3e213_train lin3e214_end lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e40_w4 lin3e251_deposit lin3e271_full lin3e274_gap lin3e272_bounds lin3e272_pass lin3e272_lift lin3e254_series lin3e254_affine lin3e41_fin lin3e274_fee lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma narrow_fourth ka v :
 (3<=ka)%nat -> series4 ka v 3 ->
 0<=fourth_Y ka v /\ 4*fourth_Y ka v<=p4 (contactWidth ka).
Proof.
 intros K H. destruct (fourth_bounds ka v H) as (B & C & D & E & _).
 set (c:=shift4 ka 1 v) in *.
 assert (V:LvD (d4K ka 0 0 0)) by exact (lvg4_K ka K).
 pose proof (train_price _ v c V (proj1 B) C) as U.
 change (Z.of_N (train_cost (front4 ka) v c)=hitCost (front4 ka) v c) in U.
 assert (R:RegSz (front4 ka)) by exact (proj1 (regA_PL ka 3 K)).
 unfold fourth_Y,contactWidth. fold c. rewrite U,hit_closed by exact R.
 split;[exact (proj1 (hit_band _ _ _ _ R B C D E))|].
 rewrite p4_eq. unfold hitY. set (P:=front4 ka) in *.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) E). nia.
Qed.
Definition short_gap ka v b := thirdGap (front4 ka) (savedGap (front4 ka) v b).
Lemma fourth_gap ka t v b :
 (3<=ka)%nat -> series4 ka v 3 ->
 (front4 ka+front4 ka+7<=t /\ t+3<=Pnx (front4 ka))%nat ->
 p4 t<=3*Z.of_nat b -> Z.of_nat b<=96*p4 t ->
 0<short_gap ka v b /\ 2*short_gap ka v b<p4 (S (Pnx (front4 ka))).
Proof.
 intros K H [L U] B A. unfold short_gap.
 assert (R:RegA (front4 ka)) by exact (regA_PL ka 3 K).
 pose proof (saved_fourth ka t v b K L B H).
 pose proof (four_pos t).
 pose proof (exact_gap _ v b R ltac:(lia)).
 pose proof (overhead_pos _ _ R (proj1 (proj1 (fourth_bounds ka v H)))).
 pose proof (compare_p4 _ _ U) as D. rewrite p4plus in D. change (p4 3) with 64 in D.
 rewrite fourS. lia.
Qed.
