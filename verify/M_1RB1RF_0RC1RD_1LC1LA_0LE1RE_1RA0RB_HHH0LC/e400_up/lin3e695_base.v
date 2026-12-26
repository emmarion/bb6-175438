From L3 Require lin3b1_jump lin3e257_measured lin3e269_low lin3e269_middle lin3e270_range lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e679_cfz lin3e679_early lin3e695_drop lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e38_sz.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e108_end.UKg AP LpN.
From L3 Require Import lin3e35_kap lin3e35_hcr.
Local Open Scope nat_scope.
Local Opaque lin3e678_range.startBand lin3e678_range.endBand.
Local Open Scope nat_scope.
Local Transparent lin3e678_range.startBand.
From L3 Require Import lin3e269_low lin3e270_range.
Local Open Scope nat_scope.
Local Opaque lin3e678_range.startBand lin3e9_inv.kap.
Local Open Scope nat_scope.
Local Opaque lin3e15_cross.WokG mZ lin3e678_scale.dropScale lin3e675_drop.dropAt.
From L3 Require Import lin3e695_drop lin3e257_measured lin3e679_early lin3e269_middle lin3e38_k2 lin3e38_lvl lin3e679_cfz.
Local Open Scope nat_scope.
Local Opaque mZ PL AP lin3e267_law.target.
Definition firstTarget k := (-3*Z.of_nat (PL k 1)-9-c2z k)%Z.
Lemma room_first k : 7<=k -> room (PL k 1) (k+5) (firstTarget k).
Proof.
 intro K. unfold room,firstTarget,c2z.
 pose proof (width_small k 0 K) as B. change (2*(k+9)<=PK k) in B.
 pose proof (P_u k ltac:(lia)) as A. pose proof (lK_Z k ltac:(lia)) as D.
 rewrite powZ_plus. change (powZ 4 5) with 1024%Z. unfold powZ.
 change (PL k 1) with (4*PK k+8). lia.
Qed.
Lemma root_lined k : 7<=k -> linedUp (lowD k 3).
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
