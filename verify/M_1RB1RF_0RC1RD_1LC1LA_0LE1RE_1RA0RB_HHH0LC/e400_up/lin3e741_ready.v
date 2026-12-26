From L3 Require lin3e206_toll lin3e20_zone lin3e221_loop lin3e476_entries lin3e476_step lin3e584_plan lin3e584_space lin3e681_scale lin3e684_depth lin3e686_select lin3e711_scale lin3e721_fund lin3e739_merge lin3e740_test lin3e93_sweep.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e221_loop lin3e476_step lin3e584_plan lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight reserve_at.
From L3 Require Import lin3e681_scale lin3e584_space lin3e476_entries lin3e684_depth lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque leafAt lin3e683_fold.countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
From L3 Require Import lin3e206_toll lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 lin3e136_foldv.vsweepV lin3e608_fold.mass lin3e683_rank.rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e721_fund lin3e740_test lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e136_foldv.vsweepV lin3e683_rank.rank.
From L3 Require Import lin3e739_merge lin3e686_select lin3e711_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque atSuffix startDepth.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Definition eightBand u := (4206931795<=Z.of_nat u<=4206931797)%Z.
Definition creditEight := (credit 4<=p4 (atSuffix-16))%Z.
Lemma branch_ready t u :
 eightBand u -> creditEight ->
 startDepth 8 (reserve_at t u)=1 /\ paidEnd 4 u /\ funded 4 t u.
Proof.
 intros B C. unfold eightBand in B. pose proof last_size. pose proof (proj1 (proj2 seven_scale)) as E.
 change (Z.of_nat (altitude 8 1)=2056492381%Z) in E.
 pose proof (altitude_line 8 1) as Y. pose proof (altitude_line 8 2) as X.
 change (4+2) with (S (4+1)) in X. rewrite show_PL in X. unfold Pnx in X.
 pose proof (altitude_mono 8 0 1 ltac:(lia)) as O.
 assert (D:u-17<=reserve_at t u<=u) by (destruct t;[rewrite <-reserve_true|rewrite <-reserve_false];lia).
 split.
 - pose proof (depth_iff 8 (reserve_at t u) 1 ltac:(lia)).
   pose proof (depth_iff 8 (reserve_at t u) 2 ltac:(lia)). lia.
 - split.
   + unfold paidEnd. refine (Z.le_trans _ _ _ C _). rewrite !p4_eq. apply Z.pow_le_mono_r;lia.
   + apply (reserve_depth 4 t u 1 (le_n _) (le_n _) ltac:(unfold level;lia)).
     change (altitude 8 1+80<=reserve_at t u). lia.
Qed.
