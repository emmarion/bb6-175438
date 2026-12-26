From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_block lin3e221_loop lin3e264_layout lin3e255_depth lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e290_peak lin3e290_sizes lin3e298_depth lin3e310_span lin3e310_payment.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition SizedEndpoint depth :=
 forall n irr l Rt v x u y a j w A b m s Q top c,
 let q:=turns depth in let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 (49<=markerAt A (Q+(q-1)) \/ 5<=ka) ->
 sized (S m) (table_at ka v x u y a j w) z Q (currentR ka A Q) q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^depth /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv output cntA due fits_at.
Theorem sized_endpoint depth : lin3e298_depth.DepthInv depth -> SizedEndpoint depth.
Proof.
 intros [[[[Span [Law _]] _] _] _]
  n irr l Rt v x u y a j w A b m s Q top c q ka N d f p ds z B L M U Y G Mark S0 T.
 assert (Root:fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q)
  by exact (proj1 S0).
 assert (P:0<q) by (unfold q,turns;pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia).
 destruct (dated_start n N l Rt ds A z Q top c T) as [E H].
 destruct (root_block n irr A Q q v 1 b B E H P Mark Root) as [W J].
 assert (Bound:2*pairsAt A Q<=N) by (unfold N;clear -J;unfold pairsAt in *;lia).
 pose proof (proj2 (size_bill n irr l Rt v x u y a j w A b m s Q top c q
   B M Y G Bound T) S0) as Test.
 exact (Law n irr l Rt v x u y a j w A b m s Q top c 2
   B L M U Y G (le_n _) W J Test T).
Qed.
Definition SizedDepth d := lin3e298_depth.DepthInv d /\ SizedEndpoint d.
Theorem sized_successor d :
 3<=d -> SizedDepth d -> SizedDepth (S d).
Proof.
 intros D [Base _]. pose proof (lin3e298_depth.depth_successor _ D Base) as H.
 exact (conj H (sized_endpoint _ H)).
Qed.
Theorem all_sized d : 3<=d -> SizedDepth d.
Proof.
 intro D. induction D.
 - pose proof (lin3e298_depth.each_depth 3 (le_n _)) as H.
   exact (conj H (sized_endpoint _ H)).
 - apply sized_successor;assumption.
Qed.
