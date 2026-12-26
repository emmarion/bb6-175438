From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e257_measured lin3e259_index lin3e34_tr lin3e41_tow lin3e504_hist lin3e514_deficit lin3e530_ledger lin3e548_cut lin3e551_read lin3e558_idle lin3e558_quiet lin3e594_prefix lin3e664_solid lin3e669_entry lin3e669_first lin3e669_origin lin3e671_law lin3e716_fields lin3e720_land lin3e729_inner lin3e730_pass lin3e786_clock lin3e786_switch lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e34_tr lin3e41_tow lin3e530_ledger lin3e594_prefix lin3e664_solid.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e514_deficit lin3e548_cut lin3e558_quiet lin3e558_idle lin3e669_origin lin3e669_entry lin3e669_first lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e551_read lin3e716_fields.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
From L3 Require Import lin3e720_land.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rootStock.
Local Opaque slots.
From L3 Require Import lin3e730_pass lin3e729_inner lin3e786_clock lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll secondOut secondTest.
Theorem landed_fields n C c B :
 let k:=level n in let d:=lowD k 3 in let r:=due k 0 in let m:=markerAt 2 C in
 7<=k -> lin3e548_cut.firstOver k C -> arrived n C B c -> secondRear k C B ->
 exists G a b T,(rootFields k C G a b T /\ slots k C=(markerAt 2 C,G,a,b) /\ T=B) /\ intact d r C m /\
 onRoot n T C [lvOf (dP d) (saved d r C m,G,a,b)] c.
Proof.
 intros k d r m K F (R & w & (z & (rs & G & a & b & t & Eq & I & E & O) & Stock & Vis & H & Y) & Rear) Solid.
 subst z. cbn [tl] in Y. subst w. rewrite visible_row in Vis.
 assert (W:saved d r C m=rs).
 { unfold d,r,m. rewrite bottom_writes by (lia || (pose proof (bottom_age k C K F);lia)). exact (eq_sym E). }
 clear E. subst rs. change (runsZ (upstairs k) t R=B) in Rear.
 exists G,a,b,(runsZ (upstairs k) t R). split.
 - split.
   + split;[exact O|]. split.
     * unfold rootStock in Stock. apply lin3e558_quiet.read_stock.
       apply lin3e558_quiet.read_stock in Stock. exact Stock.
     * rewrite Rear. exact Solid.
   + split.
     * symmetry. unfold saved,ledger in Vis. rewrite length_map,length_seq in Vis. exact Vis.
     * exact Rear.
 - split;[exact I|]. apply (root_split n R C _ c _ _ H). reflexivity.
Qed.
Definition atRoot n U dst :=
 let k:=level n in let C:=rootDate k in let T:=secondOut k C U in
 arrived n C T dst /\ secondRear k C T /\
 (secondToll k=true -> withBase n C (rowBase k U) dst).
Theorem to_root n U mid :
 let k:=level n in
 7<=k -> secondTest k -> beforeTwo n U mid ->
 exists dst,mid -[tm]->+ dst /\ atRoot n U dst.
Proof.
 intros k K Test Start.
 exact (second_switch n (rootDate k) U mid K (root_date k K) Start Test).
Qed.
Definition rootBottom k U :=
 let C:=rootDate k in
 let '(_,G,a,b):=slots k C in originalRear k G a b (secondOut k C U).
