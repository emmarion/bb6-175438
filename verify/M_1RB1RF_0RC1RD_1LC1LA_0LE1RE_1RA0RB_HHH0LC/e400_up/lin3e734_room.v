From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e546_cut lin3e548_cut lin3e549_bounds lin3e550_first lin3e641_early lin3e641_seed lin3e653_start lin3e668_law lin3e671_law lin3e702_case lin3e719_back lin3e725_space lin3e727_after lin3e734_scale.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e223_place lin3e734_scale.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper horizonX.
From L3 Require Import lin3e221_loop lin3e546_cut lin3e548_cut lin3e549_bounds lin3e550_first lin3e641_seed lin3e641_early lin3e668_law lin3e671_law lin3e702_case lin3e719_back lin3e725_space lin3e727_after.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e724_law.twoSize.
Lemma old_enough k : 7<=k -> 829<=horizonX k.
Proof.
 intro K. pose proof (early_limit k (k-7) _ ltac:(lia) (computed_second k K)) as V.
 assert (B:forall a,9<=bound_age a) by (induction a;cbn [bound_age];lia).
 pose proof (B (k-7)). cbn [bound_age] in V. lia.
Qed.
Lemma enough_turns k C :
 7<=k -> lin3e548_cut.firstOver k C -> 4<=secondTurns k C.
Proof.
 intros K F. set (x:=horizonX k).
 pose proof (old_enough k K) as L. fold x in L.
 pose proof (proj2 (proj2 (second_before_root k x ltac:(lia) (computed_second k K)))) as V.
 assert (A:callDate (beyond x)<C).
 { destruct (le_lt_dec C (callDate (beyond x))) as [N|N];[|exact N].
   exact (False_rect _ (proj2 F (prior_limit k _ _ ltac:(lia) N V))). }
 unfold callDate,beyond in A. unfold secondTurns,finalCall. fold x.
 pose proof (Nat.div_mod (x-200) 180 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (x-200) 180 ltac:(lia)).
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Theorem slots_room n q C :
 let k:=level n in let P:=Pnx (upperP k) in
 7<=k -> C=rootDate k -> lowerBand k q -> wideRoom k q ->
 upRoom 10 P (afterTwo n q C).
Proof.
 intros k P K E A H. pose proof (root_date k K) as F. rewrite <-E in F.
 destruct (budget_two n q C K A H F E) as (L & U & B).
 pose proof (Nat.mul_le_mono_r _ _ (P+3) (enough_turns k C K F)) as V.
 unfold secondSize in B. unfold upRoom,afterTwo. fold k P in L,U,B|-*.
 split;[lia|]. split;[exact L|]. split;[unfold Pnx at 1;lia|lia].
Qed.
