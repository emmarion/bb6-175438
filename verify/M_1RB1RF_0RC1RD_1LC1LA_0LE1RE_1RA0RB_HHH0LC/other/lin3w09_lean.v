From L3 Require lin3e20_zone lin3e227_upper lin3e230_cost lin3e257_div lin3e274_return lin3e288_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e530_ledger lin3e544_head lin3e549_fee lin3e551_read lin3e552_start lin3e558_quiet lin3e565_seed lin3e566_core lin3e566_stream lin3e566_weight lin3e569_track lin3e570_block lin3e570_chain lin3e570_quiet lin3e570_ready lin3e570_row lin3e570_slots lin3e582_route lin3e583_block lin3e583_pass lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e665_align lin3e672_lean lin3e695_edge lin3e695_turn lin3e768_pass lin3e774_inside lin3e774_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e566_core lin3e570_ready lin3e525_tick lin3e569_track lin3e570_row lin3e570_chain lin3e583_pass lin3e583_block lin3e594_prefix lin3e664_prefix lin3e665_align lin3e672_lean lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e695_turn lin3e570_quiet lin3e549_fee lin3e566_stream lin3e566_weight lin3e570_block lin3e570_slots lin3e582_route lin3e768_pass lin3e774_inside lin3e774_pass lin3e230_cost.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill toRow lin3e223_place.bigToken.
Local Strategy -100 [rowSend].
Local Notation rapid := lin3e318_three.rapid.
Definition leanRoute d r j := let t:=localDate j in let u:=t+3 in
 (forall v,t<=v<u -> rowFund d r v) /\ viable d r /\ rapid d /\ durable d r u /\ markedFrom d r u /\
 trainPrice d (rowPrice d r u) /\ (rowPrice d r u<lin3e227_upper.tollL (dP d))%Z /\ route (dP d) (rowPrice d r u) (feeAt d r t).
Lemma lean_prices d r h : leanRoute d r h -> payable4 d (rowCore d r h).
Proof.
 intros (F & V & _ & _ & _ & X & _). pose proof (proj1 V) as D.
 destruct (row_diagonal d r h (proj1 (proj2 D))) as (B & C & E & G).
 unfold payable4. cbv zeta. rewrite <-B,<-C,<-E,<-G.
 exact (conj (proj1 (price_bounds d r (localDate h) (F (localDate h) ltac:(lia))))
   (conj (price_bounds d r (S (localDate h)) (F (S (localDate h)) ltac:(lia)))
   (conj (proj1 (price_bounds d r (S (S (localDate h))) (F (S (S (localDate h))) ltac:(lia)))) (proj1 X)))).
Qed.
Lemma lean_ready d r h :
 RegA (dP d) -> routePaid d r h -> leanRoute d r (S h) -> rowReady d r h.
Proof.
 intros R A B. pose proof (route_lv _ _ _ A) as D.
 split;[exact D|]. split;[exact R|]. split;[exact (route_prices _ _ _ A)|].
 rewrite <-step_core by exact (proj1 (proj2 D)).
 exact (conj (lean_prices _ _ _ B) (route_rich _ _ _ R A)).
Qed.
Lemma lean_sent d r h :
 RegA (dP d) -> (forall i,i<=h -> routePaid d r i) -> leanRoute d r (S h) ->
 sentAt d r (localDate (S h)) (rowGap d r h)=childClock d r h.
Proof.
 intros R A Z0. rewrite sent_gap by exact (proj1 (proj2 (route_lv _ _ _ (A h ltac:(lia))))).
 apply stream_law. intros i I. destruct (Nat.eq_dec i h) as [->|N].
 - exact (lean_ready _ _ _ R (A h (le_n _)) Z0).
 - exact (route_ready _ _ _ R (A i I) (A (S i) ltac:(lia))).
Qed.
Lemma lean_room d r h :
 RegA (dP d) -> routePaid d r h -> leanRoute d r (S h) ->
 (0<=thirdGap (dP d) (savedAt d r (localDate (S h)) (rowGap d r h)))%Z.
Proof.
 intros R A (F & _). apply lin3e288_reserve.rich_gap;[exact R|exact (route_rich _ _ _ R A)| |].
 - exact (proj1 (price_bounds d r (localDate (S h)) (F (localDate (S h)) ltac:(lia)))).
 - pose proof (proj2 (price_bounds d r (S (localDate (S h))) (F (S (localDate (S h))) ltac:(lia)))).
   pose proof (lin3e288_class.max_width _ (route_lv _ _ _ A)). lia.
Qed.
Lemma lean_present d r u g v :
 u mod 2=0 -> RegA (dP d) -> viable d r -> rapid d -> (rowPrice d r u<lin3e227_upper.tollL (dP d))%Z ->
 (0<=rowPrice d r u)%Z -> route (dP d) (rowPrice d r u) g ->
 let w:=(passGaps d r (S u) (u/2)++[backGap (dP d) (rowPrice d r u) g],None,None)::v in
 present d r (S u) w /\ visible w=(S u/2,backGap (dP d) (rowPrice d r u) g,None,None).
Proof.
 intros Ev R V Rap Low Pos (_ & U & _) w.
 pose proof (Nat.div_mod u 2 ltac:(clear;lia)) as Du. rewrite Ev in Du.
 assert (E2:S u/2=u/2) by (symmetry;apply (Nat.div_unique (S u) 2 (u/2) 1);clear - Du;lia).
 set (rs:=lin3e594_prefix.saved d r (S u) (u/2)).
 assert (Len:length rs=u/2) by (unfold rs,lin3e594_prefix.saved,lin3e530_ledger.ledger;rewrite length_map,length_seq;reflexivity).
 assert (Ew:w=lvOf (dP d) (rs,backGap (dP d) (rowPrice d r u) g,None,None)::v) by reflexivity.
 assert (So:lin3e544_head.solid (dP d) rs).
 { destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r u) (u/2)) as [J|J].
   - pose proof (proj1 (lin3e695_edge.first_iff d r u V Rap) (or_introl J)) as B. exfalso. clear - B Low. lia.
   - assert (Q:u/2=wideMarker d r u) by (clear - M J;lia). unfold rs. rewrite Q. exact Good. }
 assert (Vw:visible w=(u/2,backGap (dP d) (rowPrice d r u) g,None,None)) by (rewrite Ew,visible_row,Len;reflexivity).
 split;[|rewrite E2;exact Vw]. split;[split|].
 - exists rs,(backGap (dP d) (rowPrice d r u) g),(@None N),(@None N),v.
   split;[exact Ew|]. split;[exact So|]. split;[rewrite Len;reflexivity|]. rewrite Len. cbn [lin3e552_start.spare].
   clear - Du. lia.
 - unfold exactCount. rewrite Vw. cbn [lin3e552_start.spare]. clear - Du. lia.
 - rewrite Ew. apply lin3e558_quiet.give_stock.
   pose proof (lin3e274_return.return_reserve (dP d) (dM d) (rowPrice d r u) g R (lin3e288_class.max_width d (proj1 V)) Pos U) as [A B].
   unfold backGap. change (B0of (dP d) (dM d)<=Z.of_N (Z.to_N (lin3e257_div.token (dP d) (rowPrice d r u) g)-2))%Z. lia.
Qed.
Theorem lean_parent d r h z Rt Tail t v :
 RegA (dP d) -> (forall l,l<=h -> routePaid d r l) -> leanRoute d r (S h) -> overRow d r h z t ->
 walks (Pnx (dP d)) (childClock d r h) t Rt v Tail ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (thirdDate h+3)) s Rt w Tail /\
   overRow d r (S h) w v.
Proof.
 intros R Pay Lean T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(lean_sent d r h R Pay Lean) in V.
 pose proof (lean_room d r h R (Pay h (le_n _)) Lean) as Room.
 destruct Lean as (F & Vi & Rap & Du & Mk & X & Low & Ro).
 destruct T as (A & E & Et).
 assert (M4:localDate (S h) mod 4=1) by (unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia).
 set (h0:=localDate (S h)) in *.
 destruct (row_three d r h0 _ z false 0 F A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h0 _ M4) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,Et in Z0.
 assert (C:(4100<=feeAt d r h0)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply lin3e558_quiet.read_stock in O. exact (proj2 O). }
 unfold sentAt in V.
 assert (V':walks (Pnx (dP d)) (further (dP d) (rowPrice d r (h0+3)) (feeAt d r h0) (savedAt d r h0 (rowGap d r h))) []
   (runsZ (Pnx (dP d)) t Rt) v Tail) by exact V.
 pose proof (train_parent d r (h0+3) s _ _ _ v Tail Vi Du Mk J X C (proj2 (proj2 Ro)) Room V') as Act.
 assert (Ev:(h0+3) mod 2=0).
 { pose proof (Nat.div_mod h0 4 ltac:(lia)) as Q. rewrite M4 in Q. symmetry. apply (Nat.mod_unique _ 2 (2*(h0/4)+2));lia. }
 destruct (lean_present d r (h0+3) (feeAt d r h0) v Ev R Vi Rap Low (proj1 X) Ro) as [Pw Vw].
 exists s. eexists. split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|].
 split;[rewrite Z0;exact Act|].
 replace (h0+4) with (S (h0+3)) by lia. split;[exact Pw|]. split;[|reflexivity].
 rewrite Vw. f_equal. f_equal. f_equal.
 rewrite <-kept_gap by exact (proj1 (proj2 (proj1 Vi))). reflexivity.
Qed.
