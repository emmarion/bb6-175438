From L3 Require lin3e227_upper lin3e318_three lin3e41_tow lin3e570_row lin3e647_price lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_edge lin3e716_iter lin3e729_caller lin3e729_row lin3e766_growth lin3e766_roll lin3e766_view lin3e771_walk.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e318_three lin3e570_row lin3e659_bound lin3e664_prefix lin3e672_lean.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e647_price lin3e695_edge lin3e729_caller lin3e729_row lin3e716_iter.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL lin3e9_unit.KR lin3e573_order.valueAt lin3e594_prefix.passGaps rowIn lin3e9_unit.AP.
From L3 Require Import lin3e766_growth.
Local Open Scope nat_scope.
Local Opaque rowPrice.
From L3 Require Import lin3e766_roll lin3e766_view lin3e672_lean lin3e716_iter lin3e664_prefix lin3e695_edge lin3e771_walk lin3e729_caller.
Local Open Scope nat_scope.
Lemma extend_stop d r m u :
 rapid d -> priceStop d r m u -> (tollL (dP d)<=rowPrice d r m)%Z ->
 priceStop d r (S m) u.
Proof.
 intros (_ & _ & _ & B & C & _) (J & Loss & H) Price.
 split;[lia|]. split;[right|exact H]. destruct Loss as [->|L];lia.
Qed.
Theorem retry_more d r i u m T :
 priceStop d r (S m) u -> readyRow d r i u (S m) -> u<=m ->
 (tollL (dP d)<=rowPrice d r m)%Z ->
 walks (dP d) (rowIn d r m) [] (retryRow d r u m T) [] (retryRow d r u (S m) T).
Proof.
 intros (_ & Loss & Old) Ready J Price.
 destruct (Ready ltac:(lia)) as (V & L & Rap & Long & Line & Dig).
 unfold retryRow,returnedRuns.
 destruct (Z.ltb_spec (rowPrice d r u) (tollL (dP d))) as [Short|Enough].
 - assert (E:u<m) by (destruct (Nat.eq_dec u m) as [->|N];lia).
   rewrite (proj2 (Nat.ltb_lt u m) E),(proj2 (Nat.ltb_lt u (S m)) ltac:(lia)).
   destruct (returnFields d r u) as [[[j G] a] b]. cbn [andb].
   apply (next_pass _ _ _ _ _ _ V Rap Line E).
   + destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
     destruct (lt_dec (wideMarker d r u) (u/2)) as [F|F].
     * pose proof (proj1 (first_iff d r u V Rap) (or_introl F)). lia.
     * replace (u/2) with (wideMarker d r u) by lia. exact Good.
   + apply (restart_visits d r i u V L Rap Long Dig).
     change (dM d<rowPrice d r u)%Z. destruct Loss;lia.
 - rewrite !Bool.andb_false_r.
   pose proof (proj2 (first_iff d r u V Rap) Enough) as Fit.
   apply (next_pass _ _ _ _ _ _ V Rap Line J (saved_start d r u V Rap Old)).
   exact (keep_later d r u (u/2) i V L Rap Long ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)
      Fit (forced_fit _ _ _ Rap Fit) Dig).
Qed.
