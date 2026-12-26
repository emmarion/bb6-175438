From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e34_tr lin3e41_tow lin3e504_hist lin3e514_deficit lin3e530_ledger lin3e548_cut lin3e551_read lin3e557_fields lin3e558_idle lin3e558_quiet lin3e594_prefix lin3e664_solid lin3e669_entry lin3e669_first lin3e669_origin lin3e671_law lin3e702_case lin3e705_end lin3e716_fields lin3e716_law lin3e716_seed lin3e718_object lin3e719_back lin3e719_fixed lin3e719_read lin3e719_room lin3e720_land lin3e720_law lin3e720_second lin3e730_pass lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e34_tr lin3e41_tow lin3e530_ledger lin3e594_prefix lin3e664_solid.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e514_deficit lin3e548_cut lin3e558_quiet lin3e558_idle lin3e669_origin lin3e669_entry lin3e669_first lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e551_read lin3e557_fields lin3e716_fields.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
From L3 Require Import lin3e720_land.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e720_second lin3e702_case lin3e705_end lin3e716_seed lin3e716_law lin3e718_object lin3e719_fixed lin3e719_back lin3e719_room lin3e719_read.
Local Open Scope nat_scope.
Local Transparent lin3e544_head.rootShape rootStock.
Local Opaque afterRootSize slots.
From L3 Require Import lin3e720_law lin3e730_pass.
Local Open Scope nat_scope.
Theorem base_fields n C c B :
 let k:=level n in let d:=lowD k 3 in let r:=due k 0 in let m:=markerAt 2 C in
 7<=k -> lin3e548_cut.firstOver k C -> withBase n C B c ->
 exists G a b T,(rootFields k C G a b T /\ slots k C=(markerAt 2 C,G,a,b) /\ T=secondTail k C B) /\ intact d r C m /\
 onRoot n T C [lvOf (dP d) (saved d r C m,G,a,b)] c.
Proof.
 intros k d r m K F (R & w & (z & (rs & G & a & b & t & Eq & I & E & O) & Stock & Vis & H & Y) & Base & Solid & Rear).
 subst z. cbn [tl] in Y. subst w. rewrite visible_row in Vis.
 assert (W:saved d r C m=rs).
 { unfold d,r,m. rewrite bottom_writes by (lia || (pose proof (bottom_age k C K F);lia)). exact (eq_sym E). }
 clear E. subst rs.
 exists G,a,b,(runsZ (upstairs k) t R). split.
 - split.
   + split;[exact O|]. split.
     * unfold rootStock in Stock. apply lin3e558_quiet.read_stock.
       apply lin3e558_quiet.read_stock in Stock. exact Stock.
     * split;[exact Solid|]. unfold secondTail in Rear. eexists. exact Rear.
   + split.
     * symmetry. unfold saved,ledger in Vis. rewrite length_map,length_seq in Vis. exact Vis.
     * exact Rear.
 - split;[exact I|]. apply (root_split n R C _ c _ _ H). reflexivity.
Qed.
From L3 Require Import lin3e720_law.
Local Open Scope nat_scope.
Local Opaque lin3e507_seq.fee lin3e288_reserve.save lin3e549_second.normalGap lin3e505_pay.exitPay lin3e525_tick.sixGap secondTail.
Theorem base_cycle n q c Y :
 let k:=level n in 7<=k -> lowerBand k q -> wideRoom k q ->
 Nat.even (S n)=true -> leftCount (S n)=1 -> 12<=rootDate k -> rootDate k mod 4=3 -> withBase n (rootDate k) Y c ->
 exists dst,c -[tm]->+ dst /\ reading (S n) (upperP k) (afterRootSize n q) (bothRear k (rootDate k) Y) dst.
Proof.
 intros k K H J E L Bound Digit A.
 set (C:=rootDate k). set (d:=lowD k 3). set (r:=due k 0). set (m:=markerAt 2 C).
 destruct (base_fields n C c Y K (root_date k K) A) as (G & a & b & T & Fields & I & Start).
 set (B:=originalRear k G a b T).
 assert (Seed:rootSeed k C C m B).
 { exists G,a,b,T. split;[exact (proj1 Fields)|]. left.
   exact (conj (proj1 (first_wide k q K H J)) (conj eq_refl (conj eq_refl eq_refl))). }
 destruct (fixed_rise n q c C m B T _ K H Seed Start (root_kept d r C m G a b T I))
    as (z & Path & Arrive).
 destruct (sweep_with n q _ z K H E L Arrive) as (v & Sweep & F).
 destruct (return_rear n q v B K H J F) as (dst & Run & D).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Path Sweep) Run)|].
 destruct Fields as (_ & Vis & T0). unfold B in D. fold k C in Vis. fold C in Bound,Digit.
 rewrite (third_phase k C Bound Digit),(request_fields k _ ltac:(lia)) in Vis.
 injection Vis as _ U V W. subst G a b T. exact D.
Qed.
