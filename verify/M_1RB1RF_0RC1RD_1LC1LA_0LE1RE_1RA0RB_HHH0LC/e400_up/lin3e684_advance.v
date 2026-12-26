From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e476_step lin3e599_paid lin3e606_gate lin3e608_fold lin3e618_gap lin3e618_stamp lin3e681_map lin3e684_fund lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e476_step lin3e606_gate.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight reserve_at.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt lin3e683_fold.countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
From L3 Require Import lin3e684_fund lin3e608_fold.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e136_foldv.vsweepV mass lin3e683_rank.rank longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e681_map lin3e618_gap lin3e618_stamp lin3e599_paid.
Local Open Scope nat_scope.
Local Opaque outDigit outGap restored LevelInv entryGap lin3e626_kind.suffix.
Definition afterSweep m t u T I dst :=
 let g:=outGap m t u T I in
 Z.of_nat g=entryGap m t u T I /\
 LevelInv m t u g (outDigit t T I) dst /\
 longReserve m t u /\ restored m (reserve_at t u) dst.
Theorem next_restored m t u T I g :
 9<=level m -> c0 -[tm]->+ g -> longReserve m t u -> foldGate m t u T I g ->
 exists dst,g -[tm]->+ dst /\ afterSweep m t u T I dst.
Proof.
 intros K B L F. pose proof L as (_ & _ & N & D & _).
 destruct (exact_fields m t u T I g ltac:(unfold level in K;lia) B F N)
   as (gd & dst & P & E & V).
 pose proof (restore_request _ _ _ (fields_full _ _ _ _ _ _ V) (D 1 ltac:(lia))) as A.
 exists dst. split;[exact P|].
 assert (H:outGap m t u T I=gd).
 { change (Z.to_nat (entryGap m t u T I)=gd). rewrite <-E. apply Nat2Z.id. }
 unfold afterSweep. rewrite H. exact (conj E (conj V (conj L A))).
Qed.
