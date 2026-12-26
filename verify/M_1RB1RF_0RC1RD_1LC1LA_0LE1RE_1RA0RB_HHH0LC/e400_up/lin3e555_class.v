From L3 Require lin3e27_geo lin3e39_inst lin3e39_link lin3e40_l3 lin3e41_fin lin3e511_scale lin3e516_digit lin3e516_order lin3e554_origin lin3e555_age lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3 lin3e41_fin lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e511_scale lin3e554_origin lin3e516_digit lin3e516_order lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Lemma upper_ticks : odd_at 16 lam3.
Proof. exists 40574743675927641144774706799077740. reflexivity. Qed.
Lemma upper_ages : odd_at 0 (muL lam3).
Proof. exists 697068788526768164716925467960110953636298750. reflexivity. Qed.
Lemma base_digit ka t :
 (60<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageBase ka t)).
Proof.
 intro K. induction t as [|t IH].
 - unfold ageBase. rewrite first_upper by exact K.
   exact (remainder_digit ka 2 K ltac:(lia) ltac:(unfold spanT;lia)).
 - change (ageBase ka (S t)) with (scG lam3 (kap3K ka) (ageBase ka t)).
   rewrite vL_scG. replace (41+16*S t)%nat with (16+(41+16*t))%nat by lia.
   rewrite (Z.mul_comm lam3),Z.mul_assoc,Z.mul_comm.
   exact (odd_times _ _ _ _ upper_ticks IH).
Qed.
Lemma history_digit ka t j :
 (60<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageValue ka t j)).
Proof.
 intro K. induction j as [|j IH];[exact (base_digit ka t K)|].
 change (ageValue ka t (S j)) with (reG lam3 (kap3K ka) (ageValue ka t j)).
 rewrite vL_reG. rewrite (Z.mul_comm (muL lam3)),Z.mul_assoc,Z.mul_comm.
 exact (odd_unit _ _ _ upper_ages IH).
Qed.
Theorem history_class ka t j :
 (60<=ka)%nat ->
 (ageValue ka t j mod mZ (ka+7)=c3h ka <-> (ka<=33+16*t)%nat).
Proof.
 intro K. unfold c3h,c3K.
 rewrite (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
   ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime).
 unfold mZ. rewrite <-p4_eq,(odd_width _ _ _ (history_digit ka t j K)). lia.
Qed.
