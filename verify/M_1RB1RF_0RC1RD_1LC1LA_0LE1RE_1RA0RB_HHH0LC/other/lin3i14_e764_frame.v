From L3 Require lin3e221_loop lin3e38_lvl lin3e39_inst lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_row lin3e584_plan lin3e584_row lin3e617_path lin3e619_join lin3e641_seed lin3e642_pay lin3e644_transfer lin3e648_rules lin3e651_due lin3e653_find lin3e653_site lin3e653_start lin3e684_depth lin3e763_chain lin3e763_facts lin3e764_clock lin3i14_e647_price lin3i14_e650_last lin3i14_e764_base lin3i14_e764_keep.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan lin3e570_row lin3e38_lvl lin3e642_pay lin3e565_seed lin3e644_transfer lin3i14_e647_price lin3e648_rules lin3e641_seed lin3e565_tail lin3e39_inst lin3i14_e650_last lin3e651_due lin3e653_find lin3e653_start lin3e684_depth lin3e763_chain lin3e763_facts.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3i14_e764_keep lin3e653_site lin3e617_path lin3e619_join.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount horizonX horizonY limitAt lin3e550_first.firstPrice rowFund lin3e644_row.rowFacts lin3e583_block.routePaid PL lamT lin3e632_row.exactRow lin3e647_price.priceStop.
From L3 Require Import lin3i14_e764_base.
Local Open Scope nat_scope.
Local Transparent lin3e644_row.rowFacts lin3e647_price.priceStop.
Local Opaque present lin3i14_e647_cut.capped.
Local Transparent profile.
Lemma add_caller n z i a m s :
 let k:=level n in let d:=profile k (S i) in let r:=amount k (S i) in
 let u:=limitAt d r m in
 k=S i+a+7 -> S i<=z -> carried n z i (S a) m s ->
 carried n z (S i) a (thirdLength u) (update s (4+i) d r m u).
Proof.
 intros k d r u E I0 (L & H & U & V).
 set (D:=windowRows k i). fold k D d r in H,U,V.
 assert (K:7<=k) by lia.
 pose proof (generated_facts k (S i) (S a) ltac:(lia) ltac:(lia)) as F.
 pose proof (profile_rules k (S i) _ _ _ 5 K ltac:(lia) F ltac:(lia)) as Rules.
 pose proof (provision_bounds k _ _ _ K (proj1 F) (proj1 Rules)) as G.
 fold d r in Rules,G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec d r m) as P. fold u in P.
 pose proof (left_enough (S a)) as T.
 pose proof (proj1 (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) L G Rules (proj1 V) P)) as B.
 assert (Len:length D=3+i) by exact (window_length k i).
 assert (A:dP d=PL (level n) (S (S (length D)))) by
   (rewrite Len;unfold d;rewrite price_at;replace (4+S i) with (S (S (3+i))) by lia;reflexivity).
 assert (J:dlam d=lamT (S (length D))).
 { rewrite Len. unfold d. replace (S (3+i)) with (S (rowIndex (S i))) by (unfold rowIndex;lia). reflexivity. }
 pose proof (narrowZ z n s _ _ _ _ _ _ 5 u K A J (time_raw z D ltac:(lia)) V Rules P ltac:(lia) (proj1 G)) as W.
 replace (S (length D)) with (4+i) in W by lia.
 set (j:=thirdLength u).
 pose proof (third_tail u ltac:(lia)) as Tail. fold j in Tail.
 assert (C:clockAt D u<=horizonX k) by
    exact (Nat.le_trans _ _ _ (lin3e619_join.earlier_clock D u m (proj1 P)) H).
 assert (Paid:due (D++[(d,r)]) j).
 { apply due_tail.
   - exact (lin3e619_join.paid_prefix D (thirdDate j) m ltac:(pose proof (proj1 P);lia) U).
   - intros l Y. apply (price_due d r u Rules (proj2 (proj2 P))). unfold thirdDate in *. lia. }
 assert (Pay:forall l,thirdDate j<=l<u -> rowFund d r l).
 { intros l Y. exact (proj1 (proj2 (proj2 Rules)) _ (proj2 (proj2 P) l (proj2 Y))). }
 assert (Eq:windowRows k (S i)=D++[(d,r)]) by reflexivity.
 unfold carried. fold k. rewrite Eq.
 split.
 - rewrite <-(shrink_left a) at 1. unfold j,thirdLength. apply Nat.Div0.div_le_mono;lia.
 - split.
   + rewrite time_tail. exact (Nat.le_trans _ _ _ (lin3e619_join.earlier_clock D _ u (proj1 Tail)) C).
   + split;[exact Paid|]. split.
     * exact (caller_limit n D d r u _ _ _ K (computed_second k K) ltac:(lia) C Paid (proj1 W) Pay).
     * exact (pin_callerZ z n _ D d r u _ _ ltac:(lia) (proj1 W) (proj2 W) Pay).
Qed.
Theorem carry_frame n z i a :
 let k:=level n in k=i+a+7 -> i<=z ->
 let '(m,s):=ordinary k i in carried n z i a m s.
Proof.
 induction i as [|i IH] in a |- *;intros k E J.
 - exact (base_carry n z a E).
 - pose proof (IH (S a) ltac:(fold k;lia) ltac:(lia)) as B.
   fold k in B. cbn [ordinary]. destruct (ordinary k i) as [m s].
   exact (add_caller n z i a m s E J B).
Qed.
