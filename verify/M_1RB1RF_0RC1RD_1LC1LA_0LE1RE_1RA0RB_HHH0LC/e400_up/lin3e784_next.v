From L3 Require lin3e221_loop lin3e38_lvl lin3e39_inst lin3e41_tow lin3e565_tail lin3e584_plan lin3e584_row lin3e641_seed lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_rules lin3e653_find lin3e653_site lin3e684_depth lin3e763_chain lin3e763_facts lin3e764_base lin3e764_clock lin3e764_keep lin3e784_parent.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e39_inst lin3e41_tow lin3e221_loop lin3e565_tail lin3e584_plan lin3e584_row lin3e641_seed lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_rules lin3e653_find lin3e653_site lin3e763_chain lin3e763_facts lin3e764_clock lin3e764_keep lin3e764_base lin3e684_depth.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque amount lin3e653_start.horizonX lin3e653_start.horizonY limitAt lin3e570_row.rowFund lin3e583_block.routePaid lamT lin3e632_row.exactRow lin3e570_row.present.
From L3 Require Import lin3e784_parent.
Local Open Scope nat_scope.
Lemma next_parent n i a m s :
 let k:=level n in let d:=profile k (S i) in let r:=amount k (S i) in
 let u:=limitAt d r m in
 k=S i+a+7 -> carried n (S i) i (S a) m s ->
 fromParent n (S i) (update s (4+i) d r m u) (windowRows k (S i))
    (profile k (S (S i))) (amount k (S (S i))) (thirdLength u).
Proof.
 intros k d r u E (L & H & U & V).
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
 pose proof (narrowZ (S i) n s _ _ _ _ _ _ 5 u K A J (time_raw (S i) D ltac:(lia)) V Rules P ltac:(lia) (proj1 G)) as W.
 replace (S (length D)) with (4+i) in W by lia.
 set (j:=thirdLength u).
 refine (parent_stop (S i) n _ D d r u _ _ ltac:(lia) (proj1 W) (proj2 W) _).
 intros l Y. exact (proj1 (proj2 (proj2 Rules)) _ (proj2 (proj2 P) l (proj2 Y))).
Qed.
