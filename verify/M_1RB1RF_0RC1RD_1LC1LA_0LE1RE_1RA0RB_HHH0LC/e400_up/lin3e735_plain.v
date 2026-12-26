From L3 Require lin3e20_zone lin3e27_geo lin3e38_lvl lin3e39_inst lin3e41_fin lin3e566_law lin3e597_fund lin3e597_order lin3e653_start lin3e725_tag.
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
From L3 Require Import lin3e38_lvl lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e41_fin lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e566_law lin3e597_order lin3e597_fund.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.vtrain thirdValue lin3e570_row.rowFund horizonY lin3e565_tail.thirdLength.
Lemma tier_residue k i : 7<=k ->
 forall x,((lamT i*x+kapT k i) mod 4=3)%Z.
Proof.
 intros K x.
 assert (D:forall j,(4 | lamT j)%Z).
 { induction j as [|j [v V]].
   - exists 17079353344%Z. reflexivity.
   - change (4 | lamNext (lamT j))%Z. unfold lamNext. rewrite V.
     exists (4*(v*muL (v*4))^2)%Z. ring. }
 rewrite (res_auto 4 _ _ (cT k i) x ltac:(lia) (D i)).
 - exact (cT_mod4 k ltac:(lia) i).
 - apply (res_tower k 0 i ltac:(lia)). pose proof (Hj9 k ltac:(lia));lia.
Qed.
Theorem plain_third k : 7<=k -> plainRow (d4K k 0 0 0) (thirdValue k 0).
Proof.
 intro K. pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 destruct (band_regular k _ ltac:(lia) X) as [[Lo _] V].
 pose proof (proj2 (fund_regular k _ _ 0 ltac:(lia) X Y
    ltac:(pose proof (proj1 Y);pose proof (proj1 (proj2 Y));lia)) (proj1 Y)) as F.
 split.
 - exact (conj (proj1 (proj1 F)) (conj (regPL k 3 ltac:(lia)) (conj V Lo))).
 - split;[|exact (tier_residue k 2 K)].
   change (Pnx (PL k 2) mod 4=0). apply Nat.mod_divide;[lia|].
   exists (PL k 2+2). unfold Pnx. lia.
Qed.
