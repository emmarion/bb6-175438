From BusyCoq Require BB62.
From L3 Require lin3e681_map lin3e684_advance lin3e690_price lin3e756_wide lin3e769_width lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Lemma pack_wide n0 m z rt t u T I (dst:Q*tape) : m=S n0 -> 0<z -> rt=lin3e756_wide.Inner -> rt=lin3e769_width.outputRoute z false ->
 lin3e684_advance.afterSweep m t u T I dst -> lin3e756_wide.Wide m t u (lin3e681_map.outGap m t u T I) (lin3e681_map.outDigit t T I) z rt dst ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk m z) dst.
Proof.
 intros -> _ E R Af W. assert (A:lin3e690_price.affordable (level (S n0)) z t u).
 { destruct W as (_ & B). rewrite E in B. unfold lin3e756_wide.band in B. exact (proj1 (proj2 (proj2 B))). }
 rewrite R in W. left. exists t,u,T,I. exact (conj A (conj Af W)).
Qed.
