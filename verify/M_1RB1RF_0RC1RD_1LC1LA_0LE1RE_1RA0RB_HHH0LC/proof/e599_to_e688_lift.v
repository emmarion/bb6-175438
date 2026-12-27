(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e246_to_i25_sizes e279_to_h90_tick e343_to_e695_law e409_to_h50_bridge e491_to_e706_join e522_to_e566_weight
 e536_to_e564_small e544_to_h24_row e547_to_h17_limit e549_to_i12_two e558_to_h89_step e570_to_e617_path e583_to_e619_place.
From L3 Require lin3e623_chain.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e599_lift.
Import lin3e41_tow lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e572_step lin3e582_flow lin3e572_depth lin3e583_chain lin3e583_depth
 lin3e583_pass.
Definition pendingReturn x v q p e :=
 q<limit x /\ exists z w,routeDepth x v q true p z /\
   routeAt (dP (desc x)) (rowIn (desc x) (base x) q) true p z false e w.
Definition parentDate q := thirdDate q+3.
Theorem pending_lift i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ forall q p e,
   pendingReturn y u q p e -> pendingReturn x v (parentDate q) p e.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split;[unfold routeFrom;rewrite E,H;exact U|].
 intros q p e (Q & z & w & A & R).
 unfold routeDepth in A. rewrite E,H in A.
 destruct (V q true p z ltac:(lia) A) as (s & S0 & J).
 destruct B as (M & _ & _ & _ & _ & F & Y & _).
 split;[unfold parentDate,thirdDate in *;lia|].
 destruct D as (P & L & K).
 assert (C:rowIn (desc y) (nextBase (desc x) (base x))=childClock (desc x) (base x)).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 rewrite E,P,C in R.
 destruct (upper_receipt _ _ q _ p _ e _ M (fun l I0=>F l ltac:(lia)) J R)
    as (a & b & Z0 & W & _).
 exists a,b. split;[|exact W].
 apply (route_join _ _ 0 (thirdDate q) 3 _ _ _ _ _ _ _ _ _ S0). exact Z0.
Qed.
End lin3e599_lift.

Module lin3e623_lift.
Import lin3e41_tow lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e572_step lin3e582_flow lin3e572_depth lin3e583_depth lin3e583_pass
 lin3e614_save lin3e614_tower lin3e615_edit lin3e615_parent lin3e599_lift lin3e623_chain.
Definition callPlan C0 g send x v q p e dep P :=
 S q+2*duration dep<=limit x /\ exists z w,routeDepth x v q true p z /\
   routeAt (dP (desc x)) (rowIn (desc x) (base x) q) true p z false e w /\
   w<>[] /\ forall y,wideCredit P y ->
     plannedCalls dep C0 g (send y) (dP (desc x)) (rowIn (desc x) (base x)) (S q) (paidRows y w).
Theorem call_lift C0 g send i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ forall q p e dep P,
   callPlan C0 g send y u q p e dep P ->
   callPlan C0 g send x v (parentDate q) p e (S dep) P.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split;[unfold routeFrom;rewrite E,H;exact U|].
 intros q p e dep P (Q & z & w & A & R & N & Grow).
 unfold routeDepth in A. rewrite E,H in A.
 destruct (V q true p z ltac:(lia) A) as (s & S0 & J).
 destruct B as (M & _ & _ & _ & _ & F & Y & _).
 split;[cbn [duration];unfold parentDate,thirdDate in *;lia|].
 destruct D as (I0 & L & K).
 assert (C:rowIn (desc y) (nextBase (desc x) (base x))=childClock (desc x) (base x)).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 rewrite E,I0,C in R,Grow.
 destruct (parent_receipt _ _ q _ p _ e _ M (fun l Z=>F l ltac:(lia)) J R)
    as (a & b & Z0 & W & O).
 exists a,b. split.
 - apply (route_join _ _ 0 (thirdDate q) 3 _ _ _ _ _ _ _ _ _ S0). exact Z0.
 - split;[exact W|]. split.
   + intro B. subst b. exact (N (eq_sym (proj2 (proj2 O)))).
   + intros t L0.
     replace (S (parentDate q)) with (thirdDate (S q)) by (unfold parentDate,thirdDate;lia).
     exact (add_caller dep C0 g (send t) (desc x) (base x) (S q) (paidRows t b) (paidRows t w) M (fun l Z=>F l ltac:(lia))
       (paid_parent _ _ _ _ _ t O N) (Grow t L0)).
Qed.
End lin3e623_lift.

Module lin3e623_root.
Import Individual62 lin3e476_step lin3e546_gate lin3e549_bounds lin3e550_first lin3e558_chain lin3e559_bill lin3e559_entry lin3e560_gap lin3e572_depth
 lin3e572_frame lin3e572_real lin3e578_head lin3e583_frame lin3e583_pass lin3e595_calls lin3e595_handoff lin3e602_plan lin3e551_gap lin3e578_gap
 lin3e614_lift lin3e614_tower lin3e614_save lin3e615_edit lin3e555_age lin3e514_deficit lin3e615_root lin3e623_chain lin3e623_lift.
Definition resumesThree C g send k h dep P w := forall v,wideCredit P v ->
 resumeAt k (S h) (paidRows v w) /\
 plannedCalls dep C g (send v) (upstairs k) (ageBase k) (S h) (List.tl (paidRows v w)).
Theorem prepare_three C g send k j x h p e dep P0 :
 6<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 callPlan C g send (secondData k x) (firstSeed k j) h p e dep P0 ->
 rootLimit k (callDate h) /\ plans k j h p e (resumesThree C g send k h dep P0).
Proof.
 intros K X O Y (Lim & t & u & A & V & N & G). change (S h+2*duration dep<=x) in Lim.
 assert (L:h<x) by lia.
 destruct (regular_prefix k j K O (proj1 Y)) as (a & T & E).
 pose proof (proj2 (call_span _ _ _ _ _ _ O T)) as P.
 pose proof (from_schedule k 0 j _ _ _ ltac:(lia) P) as B.
 pose proof (route_second_path _ _ _ _ _ _ _ A) as Upper.
 rewrite <-E in Upper.
 destruct (regular_calls k 0 h x _ _ _ _ _ _ K X ltac:(lia) B Upper) as (z & D & J & Eq).
 rewrite Nat.add_0_l in J.
 cbv beta iota zeta delta [desc base secondData] in V,G.
 rewrite input_second,size_second in G.
 rewrite input_second,size_second,<-Eq in V.
 pose proof (lin3e595_calls.regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as R.
 destruct (regular_accept _ _ _ _ _ _ _ _ K J R V) as (w & Step & Stock & W & Shape & Sent).
 split;[exact R|]. exists z,w. split.
 2:{ split;[exact Step|]. intros v Credit.
    assert (Rest:resumeAt k (S h) w).
    { replace (S (callDate h)) with (launch (S h)) in Shape by (unfold callDate,launch;lia).
      split;[exact Shape|]. split;[exact Stock|exact (gap_call k h z w ltac:(lia) J Sent)]. }
    destruct (resume_paid _ _ _ v Rest ltac:(rewrite W;exact N)) as (F & Y0).
    split;[exact F|]. rewrite Y0,W. exact (G v Credit). }
 replace (callDate h) with (callDate 0+4*h) by (unfold callDate;lia).
 exact (route_join _ _ 0 (callDate 0) (4*h) _ _ _ _ _ _ _ _ _ (prefix_actions _ _ _ _ _ _ _ _ _ P) D).
Qed.
End lin3e623_root.

Module lin3e688_lift.
Import lin3e572_depth lin3e583_depth lin3e599_lift lin3e623_lift.
Theorem stack_projection C g send I (rows:nat->rowData) depth v :
 (forall j,j<depth -> routeLink I (rows j) (rows (S j))) ->
 routeFrom (rows 0) I v ->
 exists u,routeFrom (rows depth) I u /\ forall q p e dep P,
 callPlan C g send (rows depth) u q p e dep P ->
 callPlan C g send (rows 0) v (Nat.iter depth parentDate q) p e (depth+dep) P.
Proof.
 intros L T. induction depth as [|d IH].
 - exists v. split;[exact T|]. intros q p e dep P H. exact H.
 - destruct (IH (fun j J=>L j ltac:(lia))) as (u & U & F).
   destruct (call_lift C g send _ _ _ _ (L d ltac:(lia)) U) as (y & Y & B).
   exists y. split;[exact Y|]. intros q p e dep P A.
   assert (E:Nat.iter (S d) parentDate q=Nat.iter d parentDate (parentDate q)).
   { clear. induction d as [|d IH];[reflexivity|]. exact (f_equal parentDate IH). }
   rewrite E. replace (S d+dep) with (d+S dep) by lia.
   exact (F _ _ _ _ _ (B _ _ _ _ _ A)).
Qed.
End lin3e688_lift.
