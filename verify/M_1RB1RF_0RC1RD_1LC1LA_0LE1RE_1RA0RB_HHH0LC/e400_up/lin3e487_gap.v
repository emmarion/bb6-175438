From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e38_lvk lin3e213_train lin3e89_tokj lin3e83_law lin3e92_inv lin3e92_crossz lin3e480_prices lin3e134_tok lin3e484_both lin3e219_cost lin3e484_place lin3e362_count lin3e485_same lin3e485_clock lin3e35_wok lin3e486_land lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma gap_jump ka : (6<=ka)%nat ->
 Z.of_nat (gap_at_six ka)+5*Z.of_nat (PK ka)+22<=remT ka 10 3.
Proof.
 intro K. destruct (rem_amount ka 6 K ltac:(lia)) as (E & V & _).
 pose proof (proj1 (rem_amount3 ka 10 K ltac:(lia))) as F.
 destruct (Yq_form ka 6 2 ltac:(lia) ltac:(lia)) as (x & X & _).
 destruct (Yq_form ka 10 3 ltac:(lia) ltac:(lia)) as (y & Y & _).
 rewrite (tokJ_5 _ _ _ _ X) in E. rewrite (tokJ_5 _ _ _ _ Y) in F.
 assert (D:20*Z.of_nat (PK ka)+100<=y-x).
 { pose proof (P_l ka). pose proof (uK_l ka ltac:(lia)).
   unfold Yq,cqK in X,Y. rewrite !p2_pow in X,Y.
   change (1479*(87+30*lin3e83_law.uK ka)*1*262144=5*x+2) in X.
   change (1479*(87+30*lin3e83_law.uK ka)*1021*67108864=5*y+2) in Y.
   lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (y-x) ltac:(lia) (Bq_pos ka)) as U.
 unfold gap_at_six. rewrite Z2Nat.id by lia.
 ring_simplify in U. ring_simplify in E. ring_simplify in F. lia.
Qed.
Lemma price_positive ka : (6<=ka)%nat -> 0<=charge_at ka 8.
Proof.
 intro K. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj1 (early_price ka 8 2 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as D.
 rewrite (capK_L ka H) in D.
 pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;pose proof (PZ ka H);pose proof (lZ ka H);lia)) as X.
 rewrite <-p4_eq,fourS in U. rewrite <-p4_eq in X. unfold charge_at,remT. lia.
Qed.
Lemma reserve_formula ka : (6<=ka)%nat ->
 reserve10 ka=Z.to_nat (independent (PK ka) (gap_at_six ka)-1-charge_at ka 8).
Proof. intro K. unfold reserve10. rewrite counter_num,charge_num by lia. reflexivity. Qed.
