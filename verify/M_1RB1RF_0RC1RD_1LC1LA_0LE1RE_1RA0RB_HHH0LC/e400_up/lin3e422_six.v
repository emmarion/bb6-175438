From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e233_train lin3e245_window lin3e255_run lin3e262_seed lin3e273_local lin3e281_clear lin3e283_scheme lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e389_date lin3e38_k2 lin3e390_depth lin3e390_guard lin3e391_column lin3e391_range lin3e391_test lin3e392_tune lin3e394_scale lin3e401_scale lin3e408_chain lin3e409_six lin3e40_w4 lin3e410_back lin3e410_six lin3e422_lift lin3e422_light lin3e422_rows lin3e42_fast lin3e93_sweep lin3e96_ind lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_w4 lin3e42_fast lin3e221_loop lin3e262_seed lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e283_scheme lin3e390_depth lin3e96_ind lin3e245_window lin3e372_entry lin3e388_link lin3e389_date lin3e390_guard lin3e391_test lin3e137_cnt lin3e394_scale lin3e401_scale lin3e233_train lin3e408_chain lin3e223_cycle lin3e255_run lin3e374_dates lin3e409_six lin3e410_back lin3e281_clear lin3e273_local lin3e392_tune lin3e422_light lin3e422_rows lin3e422_lift lin3e410_six lin3e391_column lin3e391_range lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque outputB rows_at scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt column_input column_fits light_rows.
Lemma date_light n irr l R top src k :
 let ka:=level n in let D:=highTable ka in let ds:=threeD ka 3 in let r:=remB ka irr 8 111 in
 initialTests n -> lifts3 ka 3 -> short_column 2 D highMode 111 r (returnSize n) top ->
 payable (tuned ka k) (column_input 2 D highMode 111 r) top ->
 DatedBoth n irr l R ds 8 highMode 111 top src ->
 light_rows ds (rows_at ds highMode 111 r top) r.
Proof.
 intros ka D ds r Test L (Fit & Band & Narrow & _) Pay [X U].
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka r in X,U. destruct (rows_at ds highMode 111 r top) as [|s t].
 { exact (False_rect _ (proj1 (proj2 U))). }
 refine (light_column 2 D highMode 111 r top s t (D 3) (sizes_ok ka 3 3 K)
   (hres2_K ka K) (proj1 U) (proj2 (proj1 (proj2 U))) X
   (high_uniform ka K (proj2 Test) L) (call111 _ _ _ _) Fit _).
 exact (hit_light (D 2) (column_input 2 D highMode 111 r) (returnSize n) top (lvg4_K ka K) (regA_PL ka 3 K) (top_limit ka k _ _ Pay) Band Narrow).
Qed.
Definition priced_date n p :=
 let ka:=level n in let irr:=branch n in let ds:=threeD ka 3 in
 let D:=highTable ka in let r:=remB ka irr 8 111 in
 exists l R y v dst,
 let out:=outputB 2 D ka irr highMode 8 48 (lin3e391_range.empty_fields y) 63 in
 (p4 (S (returnSize n))<=Z.of_nat y<=16*p4 (returnSize n))%Z /\
 short_column 2 D highMode 111 r (returnSize n) out /\
 priced_train ds (returnSize n) p v R /\ c0 -[tm]->+ dst /\
 DatedBoth n irr l R ds 8 highMode 112 (empty_top out (N.of_nat v)) dst.
Local Opaque outputB rows_at scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e369_relay.RelayAt lin3e280_gap.rebuild lin3e409_rows.installed_train.
Theorem price_date n k p lim chunks idx wait :
 let irr:=branch n in
 1<=n -> initialTests n -> lifts3 (level n) 3 -> irr=false -> far_scale (acrossSize n) p ->
 (lim<=p4 (z3 (outgoing n) (returnSize n-2)))%Z ->
 shortPath_tag n k (farS (FarO (S (S p)))) (lim,1%Z) chunks idx wait ->
 priced_date n p.
Proof.
 intros irr N Test Lift Br Size Bound (_ & _ & _ & _ & l & Rt & y & b & src & c &
    Rear & (Y & (L & U) & Tag) & Short & Pay & Run & At & Path & Stop).
 change (Z.of_nat b mod 4=1)%Z in Tag.
 assert (One:b mod 4=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod;exact Tag).
 pose proof (window111 n N Test) as W. fold irr in W.
 pose proof (span_room n irr 8 111 42 1 W ltac:(lia)) as Count.
 pose proof At as ((_ & _ & _ & I & _ & J & _) & _).
 assert (Space:2*fourMore (pairsB irr 8 111)<=cntA (S n) irr) by
   (clear - Count;destruct irr;exact Count).
 pose proof (date_light n irr l Rt _ src k Test Lift Short Pay (proj1 At)) as Limit.
 destruct (priced_lift n irr (pairsB irr 8 111) (indexB irr 8 111) (waitB irr 8 111)
   l (threeD (level n) 3) _ (remB (level n) irr 8 111) Rt (returnSize n) b p c I J Space
   (window_shrink _ _ _ _ 2 W ltac:(lia) ltac:(lia)) (scales_out n Br) Size
   (conj L (Z.le_trans _ _ _ U Bound)) One Rear Limit Stop) as (R & v & dst & Paid & Step & Next).
 exists l,R,y,v,dst. split;[exact Y|]. split;[exact Short|]. split;[exact Paid|].
 split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Path Step))|].
 set (ka:=level n) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 refine (reset_at 2 n irr l Rt 3 (ka+7) (ka+8) 3 0 0 0 8 highMode 111 _ src R
   (returnSize n) p v dst ltac:(lia) (sizes_ok ka 3 3 K) (high_uniform ka K (proj2 Test) Lift)
   (call111 _ _ _ _) (proj1 Short) (top_limit ka k _ _ Pay)
   (window_shrink _ _ _ _ 2 W ltac:(lia) ltac:(lia)) (proj1 At) (proj1 Paid) _).
 fold irr in Next |- *. destruct irr;exact Next.
Qed.
Local Opaque fundedEnd_tag shortPath_tag lin3e408_date.afterShort_tag priced_date.
