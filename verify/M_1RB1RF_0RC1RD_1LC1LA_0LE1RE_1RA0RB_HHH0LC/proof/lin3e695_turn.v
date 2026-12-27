From L3 Require Import e110_to_h08_path e184_to_e227_upper e259_to_i38_budget e27_to_xv8_fall e318_to_e675_turn e343_to_e695_law e39_to_w08_pow
 e678_to_e716_rear.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_inv lin3e41_tow.
Import lin3e227_upper lin3e9_inv lin3e41_tow lin3e695_drop lin3e39_inst lin3e573_order lin3e579_age lin3e659_bound lin3e663_drift lin3e664_prefix
 lin3e665_align lin3e675_turn.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e108_end.UKg lin3e9_unit.AP lin3b1_jump.LpN lin3e678_range.endBand lin3e678_range.startBand lin3e9_inv.kap lin3e15_cross.WokG mZ
 lin3e678_scale.dropScale lin3e675_drop.dropAt valueAt capital linedUp.
Definition markedFrom d r u :=
 forall v j,u<=v -> j<=u/2 -> (valueAt d r v j mod mZ (dh d)=dc d)%Z.
Lemma marked_later d r u :
 LvD d -> ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z ->
 alignedScan d r u -> markedFrom d r u.
Proof.
 intros D R Init v i H I. induction H as [|v H IH];[exact (Init _ I)|].
 rewrite aged_mark by (exact D || (pose proof (Nat.Div0.mul_div_le u 2);lia)).
 exact (next_digit _ _ _ _ _ (mZ_pos _) R IH).
Qed.
Theorem automatic_turns d r i u :
 viable d r -> dlam d=lamT i -> linedUp d -> markedFrom d r u ->
 forced d r u -> forall v,u<=v -> canTurn d r v.
Proof.
 intros V L A I F v J.
 destruct (drift _ _ _ _ (v-u) (proj1 V) (proj1 (proj2 (proj2 V))) L F) as [B C].
 replace (u+(v-u)) with v in B,C by lia.
 pose proof (proj1 (usable d r u V)) as M.
 destruct (Z_le_gt_dec (tollL (dP d)) (valueAt d r v (wideMarker d r v))) as [P|P].
 - left. exact P.
 - right. split;[exact B|]. split;[lia|].
   eexists. exact (proj2 (aligned_drop d _ A (I v (wideMarker d r v) J ltac:(lia)) (conj B (Z.gt_lt _ _ P)))).
Qed.
Import lin3e570_row.
Local Open Scope nat_scope.
Definition firstTest d r (_ m u:nat) :=
 u<m -> (tollL (dP d)<=rowPrice d r u)%Z.
