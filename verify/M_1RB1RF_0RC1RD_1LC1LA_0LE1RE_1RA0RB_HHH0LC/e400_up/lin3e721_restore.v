From BusyCoq Require Individual62 TM.
From L3 Require lin3e136_foldv lin3e221_loop lin3e584_plan lin3e599_paid lin3e606_gate lin3e608_fold lin3e618_gap lin3e618_stamp lin3e681_map lin3e683_fold lin3e683_rank lin3e684_advance lin3e684_sweep lin3e721_fund lin3e93_sweep lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e584_plan lin3e606_gate lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
From L3 Require Import lin3e683_rank lin3e683_fold lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
From L3 Require Import lin3e608_fold lin3e136_foldv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 vsweepV mass rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e684_sweep lin3e681_map lin3e618_gap lin3e618_stamp lin3e599_paid lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque outDigit outGap restored LevelInv entryGap lin3e626_kind.suffix.
From L3 Require Import lin3e684_advance lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e721_fund lin3e93_sweep.
Local Open Scope nat_scope.
Theorem rank_gate m z xs s W G a y t u I :
 let k:=level m in let T:=mass s W G a (ilenV xs) in
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=rank s+countItems xs ->
 Rep s W G -> vsweepV s xs=Some y -> endTests m T I u t y ->
 funded m t u /\ foldGate m t u T I (counted m s W G a (itemsV xs)).
Proof.
 intros k T K HZ DZ L R V E. destruct E as [h H P B|c r O C F A].
 - pose proof (price_from_rank m z _ _ _ _ _ _ K HZ DZ L V false) as D.
   split;[exact D|]. apply proj1 in D. exact (toMarker _ _ _ _ _ _ _ _ _ _ (proj1 D) R (sweep_lawCV _ _ _ V) H P B).
 - pose proof (price_from_rank m z _ _ _ _ _ _ K HZ DZ L V true) as D.
   split;[exact D|]. apply proj1 in D. exact (toFrozen _ _ _ _ _ _ _ _ _ _ _ (proj1 D) R (sweep_lawCV _ _ _ V)
      O (proj1 (proj2 D)) C F A).
Qed.
Theorem rank_return m z xs s W G a y t u I c :
 let k:=level m in let T:=mass s W G a (ilenV xs) in
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=rank s+countItems xs ->
 c0 -[tm]->+ c -> c=counted m s W G a (itemsV xs) ->
 Rep s W G -> vsweepV s xs=Some y -> endTests m T I u t y ->
 exists dst,c -[tm]->+ dst /\ afterSweep m t u T I dst.
Proof.
 intros k T K H D L B Eq R V E. subst c.
 destruct (rank_gate m z xs s W G a y t u I K H D L R V E) as [[Long Pay] Gate].
 pose proof (proj1 (proj2 (proj2 Long))) as N.
 destruct (exact_fields m t u T I _ ltac:(unfold k,level in K;lia) B Gate N)
   as (gd & dst & P & Eq & A).
 pose proof (restore_request _ _ _ (fields_full _ _ _ _ _ _ A) Pay) as Restore.
 exists dst. split;[exact P|].
 assert (F:outGap m t u T I=gd).
 { change (Z.to_nat (entryGap m t u T I)=gd). rewrite <-Eq. apply Nat2Z.id. }
 unfold afterSweep. rewrite F. exact (conj Eq (conj A (conj Long Restore))).
Qed.
