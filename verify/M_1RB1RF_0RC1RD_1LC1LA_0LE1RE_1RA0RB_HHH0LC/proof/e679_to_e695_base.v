(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e17_to_f74_low e232_to_e493_land e267_to_e581_range e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e318_to_e675_turn
 e38_to_e579_speed e39_to_w08_pow e445_to_i49_final e678_to_e716_rear.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e679_early.
Import lin3e41_fin lin3e20_zone lin3e35_kap lin3e38_lvl.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e9_unit.AP lin3e15_cross.WokG lin3e9_inv.mZ.
Lemma width_small k a :
 6<=k -> 2*(k+9)<=PL k a.
Proof.
 intro K. induction a as [|a IH].
 - change (2*(k+9)<=PK k). unfold PK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
 - rewrite PL_S. unfold Pnx. lia.
Qed.
End lin3e679_early.

Module lin3e695_base.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e38_sz lin3e35_kap lin3e35_hcr lin3e269_low lin3e270_range lin3e695_drop lin3e257_measured
 lin3e679_early lin3e269_middle lin3e38_k2 lin3e38_lvl lin3e679_cfz.
Local Opaque lin3e108_end.UKg LpN lin3e678_range.endBand lin3e678_range.startBand lin3e9_inv.kap lin3e15_cross.WokG lin3e678_scale.dropScale
 lin3e675_drop.dropAt mZ PL AP lin3e267_law.target.
Definition firstTarget k := (-3*Z.of_nat (PL k 1)-9-c2z k)%Z.
Lemma room_first k : 6<=k -> room (PL k 1) (k+5) (firstTarget k).
Proof.
 intro K. unfold room,firstTarget,c2z.
 pose proof (width_small k 0 K) as B. change (2*(k+9)<=PK k) in B.
 pose proof (P_u k ltac:(lia)) as A. pose proof (lK_Z k ltac:(lia)) as D.
 rewrite powZ_plus. change (powZ 4 5) with 1024%Z. unfold powZ.
 change (PL k 1) with (4*PK k+8). lia.
Qed.
Lemma root_lined k : 6<=k -> linedUp (lowD k 3).
Proof.
 intro K. split;[exact (bottom_wide k K)|]. split;[change (1<=k+5);lia|].
 destruct (width_div (k+5) (PL k 1) ltac:(pose proof (width_small k 1 K);lia)) as [a A].
 exists (firstTarget k),(2*a+c2z k/mZ (k+5))%Z. split;[exact (room_first k K)|].
 change (AP (PL k 1)-(c2z k mod mZ (k+5)-3)=firstTarget k+(2*a+c2z k/mZ (k+5))*mZ (k+5))%Z.
 rewrite (AP_R _ (regPL k 1 ltac:(lia))). unfold firstTarget.
 pose proof (pow4_L (PL k 1)) as G. change (mZ (PL k 1)=3*Z.of_N (LpN (PL k 1))+1)%Z in G.
 rewrite A in G. pose proof (Z.div_mod (c2z k) (mZ (k+5)) ltac:(pose proof (mZ_pos (k+5));lia)).
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
End lin3e695_base.
