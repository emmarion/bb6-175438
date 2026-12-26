From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e262_seed lin3e368_opening lin3e386_fund lin3e93_sweep lin3e257_budget lin3e257_peak lin3e258_scale lin3e283_scheme lin3e390_depth lin3e96_ind lin3e245_window lin3e255_run lin3e374_dates lin3e372_entry lin3e388_link lin3e389_date lin3e390_edge lin3e390_guard lin3e391_range lin3e391_test lin3e267_law lin3e272_lift lin3e391_column lin3e393_stop lin3e137_cnt lin3e394_scale lin3e401_scale lin3e233_train lin3e223_cycle lin3e409_rows lin3e409_six lin3e410_back lin3e281_clear lin3e422_rows lin3e422_lift lin3e410_six lin3e422_six lin3e257_measured lin3e411_clock lin3e411_width lin3e288_profile lin3e411_block lin3e412_wide lin3e412_six lin3e261_birth lin3e267_class lin3e413_row lin3e414_six lin3e419_grow lin3e419_tune lin3e419_six lin3e420_clock lin3e420_room lin3e421_budget lin3e421_seed lin3e298_range lin3e423_amount lin3e423_gap lin3e418_link lin3e423_block lin3e424_lifts lin3e425_enter lin3e425_end lin3e454_base lin3e454_high.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
Definition at_priced_date n p :=
 let ka:=level n in let irr:=branch n in let ds:=threeD ka 3 in
 let D:=highTable ka in let r:=remB ka irr 8 111 in
 exists R y v dst,
 let out:=outputB 2 D ka irr highMode 8 48 (lin3e391_range.empty_fields y) 63 in
 (p4 (S (returnSize n))<=Z.of_nat y<=16*p4 (returnSize n))%Z /\
 short_column 2 D highMode 111 r (returnSize n) out /\
 priced_train ds (returnSize n) p v R /\ c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix R ds 8 highMode 112 (empty_top out (N.of_nat v)) dst.
Theorem at_price_date n k p lim chunks idx wait :
 let irr:=branch n in
 1<=n -> initialTests n -> lifts3 (level n) 3 -> irr=false -> far_scale (acrossSize n) p ->
 (lim<=p4 (z3 (outgoing n) (returnSize n-2)))%Z ->
 at_shortPath_tag n k (farS (FarO (S (S p)))) (lim,1%Z) chunks idx wait ->
 at_priced_date n p.
Proof.
 intros irr N Test Lift Br Size Bound (_ & _ & _ & _ & Rt & y & b & src & c &
    Rear & (Y & (L & U) & Tag) & Short & Pay & Run & At & Path & Stop).
 change (Z.of_nat b mod 4=1)%Z in Tag.
 assert (One:b mod 4=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod;exact Tag).
 pose proof (window111 n N Test) as W. fold irr in W.
 pose proof (span_room n irr 8 111 42 1 W ltac:(lia)) as Count.
 pose proof At as ((_ & _ & _ & I & _ & J & _) & _).
 assert (Space:2*fourMore (pairsB irr 8 111)<=cntA (S n) irr) by
   (clear - Count;destruct irr;exact Count).
 pose proof (date_light n irr bottomSix Rt _ src k Test Lift Short Pay (proj1 At)) as Limit.
 destruct (priced_lift n irr (pairsB irr 8 111) (indexB irr 8 111) (waitB irr 8 111)
   bottomSix (threeD (level n) 3) _ (remB (level n) irr 8 111) Rt (returnSize n) b p c I J Space
   (window_shrink _ _ _ _ 2 W ltac:(lia) ltac:(lia)) (scales_out n Br) Size
   (conj L (Z.le_trans _ _ _ U Bound)) One Rear Limit Stop) as (R & v & dst & Paid & Step & Next).
 exists R,y,v,dst. split;[exact Y|]. split;[exact Short|]. split;[exact Paid|].
 split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Path Step))|].
 set (ka:=level n) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 refine (reset_at 2 n irr bottomSix Rt 3 (ka+7) (ka+8) 3 0 0 0 8 highMode 111 _ src R
   (returnSize n) p v dst ltac:(lia) (sizes_ok ka 3 3 K) (high_uniform ka K (proj2 Test) Lift)
   (call111 _ _ _ _) (proj1 Short) (top_limit ka k _ _ Pay)
   (window_shrink _ _ _ _ 2 W ltac:(lia) ltac:(lia)) (proj1 At) (proj1 Paid) _).
 fold irr in Next |- *. destruct irr;exact Next.
Qed.
Definition at_funded_four n p w :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in let e:=D 3 in
 exists R v u c,
 priced_train (threeD ka 3) (returnSize n) p v R /\
 offer_band (height (threeD ka 3) (returnSize n) p) u /\ seedRoom e u /\ c0 -[tm]->+ c /\
 DatedBoth n irr bottomSix R (descriptors 3 D) 24 fourMode 144 (brief (seedRow e u)) c.
Theorem at_fund_four n p w :
 let irr:=branch n in
 1<=n -> initialTests n -> lifts3 (level n) 3 -> irr=false ->
 far_scale (acrossSize n) p ->
 frozenLifts (contactWidth (level n)) (level n+9) w (target (level n) 1) -> at_priced_date n p ->
 at_funded_four n p w.
Proof.
 intros irr N Test L Br Scale Gate (R & y & v & src & _ & _ & Train & Path & Start).
 rewrite marked_reset in Start.
 pose proof (next_window n N Test) as W.
 destruct (full_block 1 n irr bottomSix R _ src (proj2 Test) L W Path Start) as (Early & dst & Run & At).
 pose proof (proj2 (proj2 (proj1 Train))) as Min.
 set (e:=height (threeD (level n) 3) (returnSize n) p) in *.
 change (p4 (S e)<=Z.of_nat v-2)%Z in Min.
 pose proof (wide_block 1 n irr bottomSix R e _ v src w (proj2 Test) L Gate W
   (past_child n p) (Z.le_trans _ _ (Z.of_nat v) Min ltac:(lia)) Start) as Wide.
 pose proof (proj1 (proj2 Wide)) as Pay.
 pose proof (block_link 1 n irr bottomSix R _ v src w ltac:(lia) Test L W Start Pay) as Join.
 destruct (scheduled_markers (lowD (level n) 3) (middle (level n) 3) (highD (level n))
   _ _ (proj1 (proj1 At))) as [Phase Count].
 destruct (seed_test (level n) w e 175 _ _ ltac:(unfold level;lia)
   (reserve_after n p Br Scale) Phase Count Wide) as [Seed Eq].
 pose proof (proj2 Eq Join) as Birth.
 pose proof (reserve_after n p Br Scale) as Sep. fold e in Sep.
 pose proof (block_offer 1 n irr bottomSix R _ v src w e ltac:(lia) Test L W Start ltac:(lia)
   Min (proj2 Train) Phase Pay) as Offer.
 destruct At as ((X & T) & _). destruct Wide as (Fit & _).
 set (ka:=level n) in *. fold irr in X,T,Fit,Pay,Seed,Birth.
 match type of X with scheduled _ _ _ _ ?a => set (top:=a) in * end.
 change (start3 1+63) with 175 in *.
 set (r:=remB ka irr 8 175) in *.
 set (ss:=rows_at (threeD ka 3) highMode 175 r top) in *.
 set (D:=payTable ka w).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (last_window n N Test) as Last.
 pose proof (span_room n irr 8 175 23 1 Last ltac:(lia)) as Room.
 destruct (retune_three n irr _ _ _ bottomSix R dst ss highMode 175 top ka w X T) as [Y U].
 destruct (two_lower (highTable ka) D highMode 175 r eq_refl eq_refl) as [Col Same].
 rewrite Col in Pay,Birth,Seed,Offer. apply Same in Fit.
 destruct (grow_both 2 D n irr bottomSix R (ka+5) (ka+6) 3 (D 3) 8 highMode 175 top dst ss 23
   eq_refl ltac:(lia) (four_ready ka w K) Last Room Y (lower_rows ka w K (proj2 Test) L)
   eq_refl Fit delays175 Pay Birth U) as (endpt & Move & End).
 exists R,v. eexists. exists endpt.
 split;[exact Train|]. split;[exact Offer|]. split;[exact Seed|].
 split;[exact (progress_trans _ _ _ _ Run Move)|].
 exact (rebase_four n irr bottomSix R w _ _ End).
Qed.
Definition at_four_short n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let e:=D 3 in
 chunks=2*pairsB irr 24 335 /\ idx=indexB irr 24 335 /\ wait=waitB irr 24 335 /\
 first_request ds (D 4) fourMode 144 191 /\
 exists R v u src dst,
 let top:=brief (seedRow e u) in
 let out:=outputB 3 D ka irr fourMode 24 144 top 191 in
 priced_train (threeD ka 3) (returnSize n) p v R /\ seedRoom e u /\
 offer_band (height (threeD ka 3) (returnSize n) p) u /\
 short_column 3 D fourMode 335 (remB ka irr 24 335)
   (height (threeD ka 3) (returnSize n) p) out /\
 DatedBoth n irr bottomSix R ds 24 fourMode 144 top src /\ c0 -[tm]->+ src /\
 c0 -[tm]->+ dst /\ at_request n irr bottomSix R ds 24 fourMode 335 out dst.
Theorem at_short_block n p w :
 let ka:=level n in let irr:=branch n in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 irr=false -> far_scale (acrossSize n) p -> at_funded_four n p w ->
 at_four_short n p w (2*pairsB irr 24 335) (indexB irr 24 335) (waitB irr 24 335).
Proof.
 intros ka irr N Test M Gate Br Scale (R & v & u & src & Train & Offer & Seed & Path & Start).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (four_window n N Test) as W. set (D:=payTable ka w).
 destruct four_clock as (Clock & Cover & _).
 destruct (priced_request 3 n irr bottomSix R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 144 (brief (seedRow (D 3) u)) src 48 191 8200%Z c0 ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia) ltac:(lia) W
   (span_room n irr 24 144 238 191 W ltac:(lia)) Path Start) as (First & dst & Run & At).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 pose proof (proj1 (upper_regular ka 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w 2 K)) as Reg.
 destruct (visit_budget 2 3 n irr bottomSix R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 144 src 47 191 8200%Z (born_fields (D 3) u) ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) (proj2 (proj2 four_clock)) ltac:(lia)
   (four_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact First|].
 exists R,v,u,src,dst. split;[exact Train|]. split;[exact Seed|]. split;[exact Offer|].
 split;[|exact (conj Start (conj Path (conj Run At)))].
 split;[exact Fit|]. exact (born_short (D 3) _ u _ _ _ L Reg (return_separation n p Br Scale) Offer Pay Eq).
Qed.
Definition at_four_stopped n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let e:=D 3 in
 chunks=2*pairsB irr 24 335 /\ idx=indexB irr 24 335 /\ wait=waitB irr 24 335 /\
 first_request ds (D 4) fourMode 144 191 /\
 exists R v u src dst endpt,
 let top:=brief (seedRow e u) in
 let out:=outputB 3 D ka irr fourMode 24 144 top 191 in
 priced_train (threeD ka 3) (returnSize n) p v R /\ seedRoom e u /\
 offer_band (height (threeD ka 3) (returnSize n) p) u /\
 short_column 3 D fourMode 335 (remB ka irr 24 335)
   (height (threeD ka 3) (returnSize n) p) out /\
 DatedBoth n irr bottomSix R ds 24 fourMode 144 top src /\ c0 -[tm]->+ src /\
 c0 -[tm]->+ dst /\ at_request n irr bottomSix R ds 24 fourMode 335 out dst /\
 let x:=column_input 3 D fourMode 335 (remB ka irr 24 335) in
 (sizeTest e (x,out)<=dM e)%Z /\ allowed e x out /\ dst -[tm]->+ endpt /\
 short_at n irr bottomSix R ds 24 fourMode 335 out endpt.
Theorem at_step_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 ad_gates (D 3) -> at_four_short n p w chunks idx wait ->
 at_four_stopped n p w chunks idx wait.
Proof.
 intros ka irr D N Test M Gate G (C & I & V & First & R & v & u & src & dst &
     Train & Seed & Offer & Short & Start & Path & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct four_clock as (Clock & _ & Cover).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 destruct (visit_budget 2 3 n irr bottomSix R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 144 src 47 191 8200%Z (born_fields (D 3) u) ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia)
   (four_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 assert (Class:fixedClass (D 3)) by
   exact (proj2 (proj2 (proj2 (ch45_K ka (ka+9) (ka+10) w (ka+11) (ka+12) 3 K)))).
 pose proof Short as (Fits & Band & Narrow & Last).
 destruct (born_end (D 3) _ u _ _ _ L Class (standard_regular ka 3 3 w 3 K)
    G Pay Eq Band Narrow Last) as (Limit & Allow & End).
 destruct (short_request 3 n irr bottomSix R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 335 _ dst (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate)
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) Fits End (proj1 At))
   as (endpt & Step & Stop).
 split;[exact C|]. split;[exact I|]. split;[exact V|]. split;[exact First|].
 exists R,v,u,src,dst. exists endpt.
 exact (conj Train (conj Seed (conj Offer (conj Short (conj Start (conj Path
   (conj Run (conj At (conj Limit (conj Allow (conj Step Stop))))))))))).
Qed.
