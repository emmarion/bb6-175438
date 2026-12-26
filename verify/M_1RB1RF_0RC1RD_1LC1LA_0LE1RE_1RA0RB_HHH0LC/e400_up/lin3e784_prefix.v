From L3 Require lin3e221_loop lin3e584_plan lin3e584_row lin3e635_stream lin3e637_depth lin3e642_clock lin3e653_site lin3e653_start lin3e763_chain lin3e764_clock lin3e764_frame lin3e764_upper lin3e781_clock lin3e781_fields lin3e781_input lin3e781_shift lin3e784_base lin3e784_clock lin3e784_keep lin3e784_next lin3e784_parent.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e584_plan lin3e584_row lin3e635_stream lin3e637_depth lin3e642_clock lin3e653_site lin3e653_start lin3e763_chain lin3e764_clock lin3e764_frame lin3e764_upper lin3e781_shift lin3e781_clock lin3e781_input lin3e781_fields.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque amount horizonX horizonY lin3e653_find.limitAt lin3e570_row.rowFund lin3e583_block.routePaid lin3e39_inst.lamT lin3e632_row.exactRow lin3e570_row.present.
From L3 Require Import lin3e784_parent lin3e784_clock lin3e784_keep lin3e784_base lin3e784_next.
Local Open Scope nat_scope.
Local Opaque profile deepState finalPrice lin3e630_seed.fourFund lin3e634_seed.next_input lin3e570_row.rowPrice.
Lemma prefix_return n z a :
 let k:=level n in k=z+a+7 ->
 let '(m,s):=ordinary k z in
 fromParent n z s (windowRows k z) (profile k (S z)) (amount k (S z)) m.
Proof.
 intros k K. destruct z as [|i].
 - exact (base_parent n a K).
 - pose proof (carry_frame n (S i) i (S a) ltac:(fold k;lia) ltac:(lia)) as H.
   fold k in H. cbn [ordinary]. destruct (ordinary k i) as [m s].
   exact (next_parent n i a m s K H).
Qed.
Theorem shifted_prefix n z a :
 let k:=level n in let D:=windowRows k z in k=z+a+7 ->
 let '(m,s):=ordinary k z in
 horizon a 10<=S m<=horizon a 11 /\
 trackedE z n s (length D) (firstDate k z) (profile k (S z)) (prior k z) (S m) (earlyClock n z).
Proof.
 intros k D K.
 pose proof (carry_frame n z z a K (le_n _)) as C.
 pose proof (prefix_return n z a K) as T.
 pose proof (ordinary_tier k z) as B.
 fold k in C,T. destruct (ordinary k z) as [m s].
 destruct C as (L & H & _ & [V _] & _).
 fold k D in V,H. pose proof (window_upper k z a D _ m K
    (window_length k z) (computed_second k ltac:(lia)) H) as U.
 split.
 - rewrite left_clock. split;[lia|]. destruct a as [|b];cbn [horizon] in *;[lia|].
   unfold parent_age in *. lia.
 - split.
   + split.
     * exact (prepaid_visits _ _ _ _ _ _ _ _ (proj2 (predecessor k z ltac:(lia) ltac:(lia))) V).
     * intros R w c Start _. destruct (T R w c Start) as (dst & Path & Hit).
       exists dst. exact (conj Path (ordinary_cut z n _ R dst (proj1 B) Hit)).
   + intros R w c Start _. destruct (T R w c Start) as (dst & Path & Hit).
     exists dst. split;[exact Path|]. unfold pinnedE,dateE,stampE.
     rewrite (proj2 (Nat.ltb_lt (tier s) (4+z)) ltac:(lia)). exact Hit.
Qed.
