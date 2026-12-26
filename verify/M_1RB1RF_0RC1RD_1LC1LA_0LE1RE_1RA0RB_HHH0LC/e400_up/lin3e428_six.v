From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e245_window lin3e255_run lin3e257_budget lin3e257_peak lin3e261_birth lin3e267_class lin3e267_law lin3e272_lift lin3e281_clear lin3e283_scheme lin3e287_test lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e38_k2 lin3e390_depth lin3e390_guard lin3e391_column lin3e391_test lin3e394_scale lin3e401_scale lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e422_light lin3e423_amount lin3e425_six lin3e426_reset lin3e426_six lin3e428_return lin3e428_rows lin3e42_fast lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e283_scheme lin3e287_test lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e390_guard lin3e391_test lin3e267_law lin3e272_lift lin3e394_scale lin3e401_scale lin3e223_cycle lin3e409_rows lin3e255_run lin3e374_dates lin3e281_clear lin3e257_peak lin3e261_birth lin3e267_class lin3e419_tune lin3e38_k2 lin3e137_cnt lin3e420_clock lin3e420_room lin3e423_amount lin3e425_six lin3e426_reset lin3e426_six lin3e422_light lin3e428_rows lin3e428_return lin3e391_column.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque outputB rows_at scheduled TInv lin3e227_relay.balanceAt column_input column_fits light_rows.
Lemma dated_light_four n irr l R top src w h :
 let ka:=level n in let D:=payTable ka w in let ds:=descriptors 3 D in let r:=remB ka irr 24 335 in
 initialTests n -> lifts3 ka 3 -> frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 short_column 3 D fourMode 335 r h top ->
 (sizeTest (D 3%nat) (column_input 3%nat D fourMode 335%nat r,top)<=dM (D 3%nat))%Z ->
 DatedBoth n irr l R ds 24 fourMode 335 top src ->
 light_rows ds (rows_at ds fourMode 335 r top) r.
Proof.
 intros ka D ds r Test L Gate (Fit & Band & Narrow & _) Limit [X U].
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka r in X,U. destruct (rows_at ds fourMode 335 r top) as [|s t].
 { exact (False_rect _ (proj1 (proj2 U))). }
 refine (light_column 3 D fourMode 335 r top s t (D 4) (four_ready ka w K)
   (hres2_K ka K) (proj1 U) (proj2 (proj1 (proj2 U))) X
   (four_uniform ka w K (proj2 Test) L Gate) (call335 _ _ _ _ _) Fit _).
 exact (hit_light (D 3) (column_input 3 D fourMode 335 r) h top
   (fifth_ok ka (ka+11) (ka+12) 3 K) (regA_PL ka 4 K) Limit Band Narrow).
Qed.
Definition bounded_date n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let e:=D 3 in
 let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 336 /\ idx=indexB irr 24 336 /\ wait=waitB irr 24 336 /\
 exists l R v u dst,
 let top:=brief (seedRow e u) in let out:=outputB 3 D ka irr fourMode 24 144 top 191 in
 offer_band h u /\ capped_bare ds h v R /\ c0 -[tm]->+ dst /\
 DatedBoth n irr l R ds 24 fourMode 336 (empty_top out v) dst.
Local Opaque scheduled outputB rows_at TInv lin3e227_relay.balanceAt cntA lin3e426_rows.installed_bare.
Theorem bounded_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 irr=false -> far_scale (acrossSize n) p -> four_stopped n p w chunks idx wait ->
 bounded_date n p w (2*pairsB irr 24 336) (indexB irr 24 336) (waitB irr 24 336).
Proof.
 intros ka irr D N Test M Gate Br Scale (_ & _ & _ & _ & l & Rt & a & u & src & mid & c &
     Train & Seed & Offer & Short & Start & _ & Run & At & Limit & _ & Step & Stop).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (last_room n N Test) as W. fold ka irr in W.
 pose proof (span_room n irr 24 335 47 1 W ltac:(lia)) as Count.
 pose proof At as ((_ & _ & _ & I & _ & J & _) & _).
 assert (Space:2*fourMore (pairsB irr 24 335)<=cntA (S n) irr) by
   (clear - Count;destruct irr;exact Count).
 set (h:=height (threeD ka 3) (returnSize n) p) in *.
 set (ds:=descriptors 3 D).
 pose proof (window_shrink _ _ _ _ 2 W ltac:(lia) ltac:(lia)) as Small.
 pose proof (dated_light_four n irr l Rt _ mid w h Test M Gate Short Limit (proj1 At)) as Light.
 destruct (bounded_return_four n irr (pairsB irr 24 335) (indexB irr 24 335) (waitB irr 24 335)
   l ds _ (remB ka irr 24 335) Rt h c I J Space Small
   (bare_scale n p w Br Scale) (proj1 (proj1 Train)) Light Stop) as (R & v & dst & Paid & Back & Next).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists l,R,v,u,dst. split;[exact Offer|]. split;[exact Paid|].
 split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Step Back))|].
 pose proof (bare_reserve (D 0) (row_tail 3 D) h v R ka K eq_refl (four_ready ka w K) (proj1 Paid)) as Cap.
 refine (reset_reserved 3 n irr l Rt 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w 24 fourMode 335 _ mid R v
   dst ltac:(lia) (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate)
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) (proj1 Short) Limit Small (proj1 At) Cap _).
 fold irr in Next |- *. destruct irr;exact Next.
Qed.
Local Opaque four_stopped.
