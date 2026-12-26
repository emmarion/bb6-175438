(* lin3ya0_z_w48_c_y01h_three: lin3w48_c_y01h_three, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop lin3e83_law lin3h92_meter lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x38_band lin3x38_three lin3xs6_z_x38_three lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e83_law lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3y01g_cap.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_y01h_three.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq.
Local Notation level := lin3e221_loop.level.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation measuredL := lin3h92_meter.measuredL.
Definition threeT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (160*1021+1) 1 &&& overT k Q (5*256*1021) 1 &&& (if overT k Q (1280*256) 1 then true else overT k Q (15*256*1021) 4).
Theorem three_ok n Q : (9<=level n)%nat -> turnT (level n) Q=true -> threeT (level n) Q=true -> lin3xs6_z_x38_three.threeBand n.
Proof.
 intros K T H. assert (K7:(7<=level n)%nat) by (clear - K;lia).
 unfold threeT in H. repeat rewrite lazy_and in H. destruct H as (((F & A) & B) & D). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (160*1021+1) 1 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (5*256*1021) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 assert (Hd:1*2^pK (level n)<=1280*256*measuredL (level n) (lastTurnL (level n)) \/ 4*2^pK (level n)<=15*256*1021*measuredL (level n) (lastTurnL (level n))).
 { destruct (overT (level n) Q (1280*256) 1) eqn:S;[left;exact (over_ok _ _ Q E Y (1280*256) 1 ltac:(discriminate) ltac:(discriminate) S)|
   right;exact (over_ok _ _ Q E Y (15*256*1021) 4 ltac:(discriminate) ltac:(discriminate) D)]. }
 apply (lin3x38_band.line_three_price n K7 (first_ok n Q K7 T F) P);revert A B Hd P;generalize (measuredL (level n) (lastTurnL (level n))),(2^pK (level n));clear;intros;lia.
Qed.
End WidthS.
