From BusyCoq Require TM.
From L3 Require lin3e565_seed lin3e565_tail lin3e570_row lin3e647_cut lin3e650_last lin3e650_root lin3e653_site lin3e764_clock lin3e764_keep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e565_seed lin3e565_tail lin3e570_row lin3e647_cut lin3e650_root lin3e650_last lin3e653_site lin3e764_clock lin3e764_keep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_find.limitAt rowFund lin3e583_block.routePaid lin3e39_inst.lamT lin3e632_row.exactRow present.
Definition fromParent n z s ds d r m :=
 forall R w c, callerState n ds d r R m w c ->
 exists dst,c -[tm]->+ dst /\ pinnedZ z n s R dst.
Lemma parent_stop z n s ds d r m f y :
 let j:=thirdLength m in
 9<=m -> hasLimit n ds d r m ->
 returnsZ z n s d r m (callerState n ds d r) ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 fromParent n z s (ds++[(d,r)]) f y j.
Proof.
 intros j M [V _] Stop F R w c (v & B & C & Y).
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (p & H & P & E & _).
 rewrite clock_snoc in B,Y.
 apply (pin_residualZ z n s d r _ m (thirdDate j) R p c (proj1 V) Stop (third_tail m M) F P ltac:(rewrite E;reflexivity)).
 exists v. exact (conj B (conj H Y)).
Qed.
Lemma ordinary_tier k z :
 let '(_,s):=ordinary k z in 1<=tier s<=3+z.
Proof.
 induction z as [|z IH].
 - change (1<=tier (fourthSite k)<=3).
   unfold fourthSite,lowerSite,update.
   repeat match goal with |-context [if ?b then _ else _]=>destruct b end;cbn [tier];lia.
 - cbn [ordinary]. destruct (ordinary k z) as [m s].
   unfold update. destruct Nat.ltb;cbn [tier];lia.
Qed.
Lemma ordinary_cut z n s R dst :
 1<=tier s -> pinnedZ z n s R dst -> cutAt n R dst.
Proof.
 intros T (_ & _ & _ & F & L & J & G & a & b & t & E).
 exists (tier s-1),(dateZ z s),(row s),(initial s),(age s). exists (marker s),G,a,b,t.
 replace (S (tier s-1)) with (tier s) by lia. exact (conj F (conj L (conj J E))).
Qed.
