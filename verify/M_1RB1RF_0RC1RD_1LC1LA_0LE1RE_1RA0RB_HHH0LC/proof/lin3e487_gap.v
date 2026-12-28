From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e121_to_e202_path e15_to_e17_bval e210_to_e690_price e21_to_e196_balance
 e221_to_e308_gate e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range e9_to_e16_pi.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e35_kap lin3e134_tok lin3e93_sweep.
Import lin3e35_kap lin3e36_res lin3e17_law lin3e38_lvk lin3e213_train lin3e89_tokj lin3e83_law lin3e92_inv lin3e92_crossz lin3e480_prices lin3e134_tok
 lin3e484_both lin3e219_cost lin3e485_same lin3e485_clock lin3e35_wok lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Z.of_nat N.of_nat.
Lemma gap_jump ka : (4<=ka)%nat ->
 Z.of_nat (gap_at_six ka)+5*Z.of_nat (PK ka)+22<=remT ka 10 3.
Proof.
 intro K. destruct (rem_amount ka 6 K ltac:(lia)) as (E & V & _).
 pose proof (proj1 (lin3e493_land.early_data ka 10 3 K ltac:(lia) ltac:(lia))) as F.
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
Local Transparent Z.of_nat N.of_nat.
Lemma price_positive ka : (4<=ka)%nat -> 0<=charge_at ka 8.
Proof.
 intro K. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj1 (linear_price ka 8 2 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as D.
 rewrite (capK_L ka H) in D.
 pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;pose proof (PZ ka H);pose proof (lZ ka H);lia)) as X.
 rewrite <-p4_eq,fourS in U. rewrite <-p4_eq in X. unfold charge_at,remT. lia.
Qed.
