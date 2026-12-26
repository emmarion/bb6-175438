(* lin3xs6_z_i42_markers: lin3i42_markers WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i42_markers. *)
From L3 Require lin3e105_skel lin3e136_foldv lin3e233_pass lin3e714_reserve lin3xs6_z_e714_reserve lin3e727_six lin3xs6_z_e727_six lin3e740_end lin3xs6_z_e740_end lin3e740_finish lin3e740_train lin3xs6_z_e740_train lin3e93_sweep.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e136_foldv lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e714_reserve lin3xs6_z_e714_reserve lin3e740_train lin3xs6_z_e740_train lin3e740_end lin3xs6_z_e740_end lin3e233_pass lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e740_finish.
From L3 Require Import lin3i42_markers.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt lin3e683_fold.countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
Local Open Scope nat_scope.
Local Opaque p4 vsweepV lin3e608_fold.mass lin3e683_rank.rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
Local Open Scope nat_scope.
Local Opaque lin3e681_map.outDigit lin3e681_map.outGap lin3e599_paid.restored lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
Local Open Scope nat_scope.
Local Transparent vsweepV lin3e683_rank.rank.
Lemma read_markersR r P q p b s :
 (1<=r)%Z -> trainRoom P q p -> funding r false P q b s ->
 exists a,vsweepV s (finalItems P p)=Some a /\
 margin r (p4 P) KV 1 (endSize q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Rr Room H. destruct (tail_end r P q p b s Rr Room H) as (a & E & A).
 exists a. split;[|exact A].
 change (match vobj s (lastObj p (finishPay P)) with |Some x=>Some x |None=>None end=Some a).
 rewrite E. reflexivity.
Qed.
