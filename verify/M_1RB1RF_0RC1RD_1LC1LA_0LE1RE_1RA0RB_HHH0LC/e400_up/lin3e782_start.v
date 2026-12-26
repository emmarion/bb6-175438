From L3 Require lin3e40_w4 lin3e641_seed.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e641_seed.
Import ListNotations.
From L3 Require Import lin3e40_w4.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e39_inst.lamT lin3e39_inst.kapT lin3e634_seed.next_input lin3e20_zone.Pnx lin3e93_sweep.p4 lin3e579_speed.speed.
Lemma covers_smaller k i V W h :
 covers k i V h -> (0<W<=V)%Z -> covers k i W h.
Proof.
 intros [A B] [C D]. split;[exact C|].
 refine (Z.le_trans _ _ _ _ B).
 apply Z.mul_le_mono_nonneg_l;[|exact D].
 pose proof (lamT_ge i). apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.
