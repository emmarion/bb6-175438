From L3 Require lin3e20_zone lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e39_inst lin3e42_fast lin3f62_scale lin3i12_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_lvl lin3e39_inst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope Z_scope.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4.
From L3 Require Import lin3e39_inst lin3e42_fast lin3f62_scale lin3i12_scale.
Local Open Scope Z_scope.
Definition c6z k := 17+18*Z.of_nat (PL k 4)+10*c5z k.
Lemma fifth_const k : (3<=k)%nat ->
 c6z k=cT k 4+(64*4^Z.of_nat (PL k 4)+640*4^Z.of_nat (PL k 3)+6400*4^Z.of_nat (PL k 2)+64000*4^Z.of_nat (PL k 1)).
Proof.
 intro K. rewrite <-(cTf_eq k 4 K).
 change (cTf k 4) with (4+CONLf (PL k 4)+10*cTf k 3).
 rewrite (cTf_eq k 3 K),conl_closed. pose proof (fourth_const k K) as T. unfold c6z.
 generalize dependent (c5z k). generalize (cT k 3) (4^Z.of_nat (PL k 4)) (4^Z.of_nat (PL k 3)) (4^Z.of_nat (PL k 2)) (4^Z.of_nat (PL k 1)).
 intros. lia.
Qed.
Lemma fifth_room k : (7<=k)%nat -> (2*(8*k+96)<=PbK k /\ 8*k+96<=PL k 5)%nat.
Proof.
 intro K. pose proof (lK_Z k ltac:(lia)) as G.
 assert (E:4^Z.of_nat k=2^Z.of_nat k*2^Z.of_nat k) by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (Z.pow_gt_lin_r 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as L.
 assert (S7:2^7<=2^Z.of_nat k) by (apply Z.pow_le_mono_r;lia).
 set (Y:=2^Z.of_nat k) in *. assert (H:128*Z.of_nat k<4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 assert (H2:16384<=4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 cbn [PL]. unfold Pnx,PK,PbK,P0K. lia.
Qed.
