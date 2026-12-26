From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_jump lin3e258_forecast lin3e258_scale lin3e259_index lin3e259_linked lin3e259_shape lin3e263_age lin3e263_scheme lin3e273_local lin3e283_age lin3e287_limit lin3e287_test lin3e288_table lin3e289_lower lin3e289_part lin3e289_zero lin3e290_peak lin3e295_lift lin3e38_up lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_budget lin3e273_local lin3e259_index lin3e257_free lin3e259_linked lin3e257_counts lin3e259_shape lin3e258_scale lin3e289_lower lin3e288_table lin3e283_age lin3e287_test lin3e290_peak lin3e257_jump lin3e289_zero lin3e295_lift lin3e289_part lin3e287_limit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e259_origin.incoming lin3e257_gate.outR affineAt payable lin3e257_peak.sizeTest.
Theorem summit_cost n (D:nat->ldat) mode Q r i top s t :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 timed ds (s::t) mode Q top -> uniform n D ->
 synced n (Stamp mode n 0) Q i ->
 lower_sizes n D mode Q r i ->
 payable (D n) (summit n D mode Q r i)
   (result_at n D (Stamp mode n 0) Q r top i) ->
 cost_at n D (Stamp mode n 0) Q r top i.
Proof.
 revert D mode Q r i s t. induction n as [|n IH];intros D mode Q r i s t ds L K T F X U Y Test Pay.
 - destruct X as [A [_ <-]].
   change (maximum (D 0) i r (brief s)).
   change (payable (D 0) (affineAt (D 0) r i) (snd (jumpR (D 0) r (brief s) i))) in Pay.
   pose proof (proj1 (proj2 (proj1 L))) as P.
   rewrite jump_exact,<- (balance_index _ _ (brief s) _ P) in Pay by exact P.
   pose proof (proj1 (proj1 (pay_split _ _) Pay)) as Z0.
   assert (Max:maximum (D 0) (S i) r (brief s)).
   { intro M. replace (S i-1) with i by lia. rewrite jump_exact by exact P. exact Z0. }
   intro M. rewrite jump_exact by exact P.
   exact (earlier _ _ _ _ (proj1 L) (input_nonneg _ _ _ (proj1 L) (proj1 T) F)
      Max (i-1) ltac:(lia)).
 - destruct X as [A Next]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   destruct (U 0 ltac:(lia)) as [W G].
   destruct Y as [[Clock Low] Y]. rewrite age_lower in Y. rewrite lost_zero in Low.
   destruct Test as [Fit Rest].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) F) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   change (clockAt Q=0) in Clock. cbv zeta in E. rewrite P,M,Clock in E.
   destruct E as [E B].
   change (start_fields (D 0) (Stamp mode (S n) 0) Q r=brief s) in E.
   change (prior_income (D 0) mode Q r=u) in B.
   assert (B0:first_input (D 0) (Stamp mode (S n) 0) Q r=u) by exact B.
   cbn [cost_at]. rewrite E,B0,age_lower. split.
   + pose proof (proj2 (row_maximum _ _ _ _ _ _ _ _ (proj1 L)
       (proj1 (proj2 (proj2 L))) K J (proj1 T) F (proj1 Init) A W G) Fit) as Paid.
     exact (partial_needed _ i _ _ (proj1 L) (fun j I0=>Paid j ltac:(lia))).
   + cbn [summit result_at] in Pay. rewrite B,B0,age_lower in Pay. rewrite B in Rest.
     exact (IH (fun j=>D (S j)) (older mode) (upperTime mode Q) u (i/4) z t
       (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
       (initial_first _ _ _ _ _ J Init) Next (fun j I0=>U (S j) ltac:(lia)) Y Rest Pay).
Qed.
