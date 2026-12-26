From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e259_block lin3e259_index lin3e263_age lin3e264_layout lin3e268_profile lin3e283_live lin3e283_request lin3e284_depth lin3e284_shelf lin3e287_level lin3e288_table lin3e289_level lin3e289_lower lin3e290_peak lin3e310_payment lin3e310_span lin3e312_block lin3e312_root lin3e41_fin lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e259_index lin3e263_age lin3e259_block lin3e221_loop lin3e264_layout lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e290_peak lin3e289_lower lin3e310_payment lin3e312_root lin3e312_block lin3e310_span lin3e289_level lin3e284_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition PriceEndpoint q :=
 forall n irr l Rt v x u y a j w A b m s Q top c,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 (49<=markerAt A (Q+(q-1)) \/ 5<=ka) ->
 block_prices ka A b m Q q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv lin3e290_sizes.sized block_prices fits_at output cntA lin3e284_flow.fields lin3e284_flow.charges due.
Theorem arithmetic_span q : 0<q -> PriceEndpoint q.
Proof.
 intros D n irr l Rt v x u y a j w A b m s Q top c ka N d f p ds z
   B L M U Y G Mark Pay T.
 pose proof (proj2 (block_criterion n irr l Rt v x u y a j w A b m s Q top c q
    M (sync_zero _ _ _ _ Y) T) Pay) as Fits.
 assert (Root:fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q)
  by exact (proj1 Fits).
 destruct (dated_start n N l Rt ds A z Q top c T) as [E H].
 destruct (root_block n irr A Q q v 1 b B E H D Mark Root) as [W J].
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T) as Bound.
 pose proof (proj2 (size_bill n irr l Rt v x u y a j w A b m s Q top c q
   B M Y G Bound T) Fits) as Test.
 destruct (cost_equivalence n irr l Rt v x u y a j w A b m s Q top c 2 q
    B M Y G W Bound T) as [F Eq].
 destruct (all_spans q D n irr l Rt v x u y a j w A b m s Q top c 2
    B L M ltac:(lia) (le_n _) W J (proj2 F Test) T) as (dst & P & End).
 split;[unfold pairsAt;lia|]. exists dst. split;[exact P|].
 assert (No:after_due m b s (Q+q)=m).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+q));[lia|reflexivity]. }
 rewrite No in End. unfold ka. rewrite <-(Eq Test). exact End.
Qed.
