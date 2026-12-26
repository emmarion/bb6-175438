(* lin3xs6_z_v23_head: lin3v23_head WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v23_head. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e38_lvl lin3e41_tow lin3e437_six lin3e525_tick lin3e554_source lin3e653_start lin3e659_bound lin3e664_prefix lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_second lin3e725_tag lin3e728_guard lin3e729_caller lin3e729_slots lin3e786_switch lin3e787_seed lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f71_body lin3f79_base lin3i06_rear lin3xs6_z_i06_rear lin3i24_top lin3xs6_z_i24_top lin3v05_band lin3v06_coarse lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_root lin3xs6_z_v22_root lin3v22_second lin3xs6_z_v22_second lin3v23_chain lin3xs6_z_v23_chain lin3v23_rows lin3xs6_z_v23_rows lin3w07_pair lin3xs6_z_w07_pair.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e331_unit lin3e525_tick lin3e659_bound lin3e664_prefix lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_law.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e695_law lin3e671_law lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e729_slots lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e729_slots lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e671_law lin3e720_second lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard.
From L3 Require Import lin3e705_end lin3e331_unit lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e787_seed lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e695_law.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e664_prefix lin3e725_tag lin3e720_second lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e728_guard lin3e729_slots lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e695_law lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e664_prefix lin3e725_tag lin3f27_fold lin3e653_start.
From L3 Require Import lin3f71_body lin3e725_tag lin3f27_link lin3xs6_z_f27_link lin3i24_top lin3xs6_z_i24_top lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3v23_head.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Theorem second_gaps_front r k C fr q s :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let w:=wideMarker d r2 m in
 (1<=r)%Z -> 7<=k -> 64<=q -> q+m<=limit P2 ->
 frontAt r P2 fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt r P2 (afterGaps fr w) (q+w-gapAdj fr w) e /\ w<=m/2 /\
  forall B,den (secondTail k C B) 0inf=obj (den (rearAfter d r2 x (x/2) (S (m-x)) B) 0inf).
Proof.
 intros P2 d r2 m x w R K Q Lim A.
 pose proof (plain_second k K) as Pl. fold d r2 in Pl.
 destruct (emitted_tags d r2 m Pl) as (Len & Tg). fold w in Len,Tg.
 destruct (usable d r2 m (proj1 Pl)) as (Wm & _). fold w in Wm.
 pose proof (Nat.Div0.mul_div_le m 2) as Hm.
 change (dP d) with P2 in Tg.
 assert (L:128<=P2) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1';change (976<=upperP k) in F1';unfold P2,Pnx;lia).
 destruct (gaps_front r P2 fr _ q s R L Tg Q ltac:(rewrite Len;lia) A) as (e & E & Me).
 rewrite Len in Me.
 do 2 eexists. exists e. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|]. split;[exact Me|]. split;[exact Wm|].
 intro B. unfold secondTail. cbv zeta. fold d r2 m x w. rewrite trailRuns_den,markers. reflexivity.
Qed.
Definition childSecondF n (f:bool) mg3 fr3 : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in let v:=returnFields d r2 x in
 let lo:=4*P+45 in let hi:=limit P+P+2+m/2 in
 rOK mg3 /\
 forall q s,lo<=q<=hi -> lin3xs6_z_f17_row.rowAt 21 P2 f q 3 s ->
  exists obj len e q',lin3f79_base.StepOKL s obj len e /\
   frontAt mg3 (Pnx P2) fr3 q' e /\
   q+T*(P2+3)<=q'<=q+T*(P2+3)+x/2+3*P2+10 /\
   forall Tt,den (rearAfter d r2 x (x/2) T (slotRuns P2 v Tt)) 0inf=obj (den Tt 0inf).
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_second_anyF n z f :
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> lin3w07_pair.secondEnds0 n -> childSecondF n f (21+botMg v)%Z (botFront lin3f27_link.FE v).
Proof.
 intros k C P d r2 x v Kz (T5 & EF).
 set (m:=finalCall C). set (T:=S (m-x)).
 assert (K:7<=k) by lia.
 destruct (lin3e668_law.final_bounds k C K (lin3e671_law.root_date k K)) as [XF _]. cbv zeta in XF. fold x C m in XF.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m<=P) by (clear -C12 CH HF EP;lia).
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 fold k C m x in T5.
 destruct (lin3f71_body.body_rooms P T (x/2) (m/2) T5 ltac:(unfold T;clear -XF MP C12 CH HF EP;lia) ltac:(clear -XF MP X2';lia) ltac:(clear -MP M2';lia)) as (A & B & E).
 pose proof (lin3e728_guard.two_ends k C K (lin3e671_law.root_date k K) EF) as Gd.
 destruct (Nat.eq_dec (x mod 4) 0) as [D|D].
 - destruct (lin3xs6_z_w07_pair.second_pair_guard k C _ _ K Gd D A B E) as (nn & y & g & Ev & Bg).
   fold d r2 x in Ev. unfold v. rewrite Ev.
   unfold childSecondF. cbv zeta. fold k C P d r2 x m. rewrite Ev.
   change (21+botMg (nn,sixGap (Pnx P),Some y,Some g))%Z with (21+2)%Z.
   change (botFront lin3f27_link.FE (nn,sixGap (Pnx P),Some y,Some g)) with lin3f27_link.F1.
   split;[unfold rOK;lia|].
   intros q s Q M.
   destruct (lin3xs6_z_w07_pair.body_link_pair 21 d r2 x (m-x) nn y g f _ _ q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
   exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
 - pose proof (lin3xs6_z_v22_second.second_body_guard_any k C _ _ K Gd D A B E) as Bg.
   unfold childSecondF. cbv zeta. fold k C P d r2 x m v.
   split;[pose proof (botMg_bound v);unfold rOK;lia|].
   intros q s Q M.
   destruct (body_link2 21 d r2 x (m-x) v f _ _ q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
   exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
Qed.
Local Opaque rearAfter horizonX.
Local Transparent secondOut.
Theorem head_low n z mode hh cb fr' :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> childStopH n mode hh cb ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV /\ 0<wideMarker d r2 m) ->
 secondToll k=true -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_v23_chain.childHead lin3v23_rows.lowaS lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass First L12 Cq3 Ph Toll SE.
 assert (K7:7<=k) by lia.
 destruct (child_second_anyF n z false Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_v23_chain.childHead. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (seedAt k U) as [[u m0] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m0 base Seed Td Pay) as (Eh & Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft (S n) h) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 unfold seedAt in Seed. cbv zeta in Seed. fold k C in Seed.
 destruct (first_dec k C) as [X|NF];[|contradiction].
 injection Seed as Eu _ <-.
 rewrite <-Eu in Low,Up,Lt,Tq.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1'. change (976<=P) in F1'.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F1' C0;unfold Pnx;lia).
 assert (Yhi:y+3*P+12<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 assert (Ph':C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV) by (destruct Ph as [H|(H1 & H2 & _)];[left;exact H|right;exact (conj H1 H2)]).
 destruct (lin3xs6_z_v22_root.root_bottom_front k U 19 fr' y e K7 L12 Ph' ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) Y4 Yhi Rw)
   as (o2 & l2 & e2 & y2 & Path & Mg & Wy & I2).
 fold C P in Mg,Wy,I2.
 pose proof (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg) as Mg21.
 assert (Cq:C<=P0K k) by lia.
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+m<=limit (Pnx P)).
 { clear -Yhi Wy Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (second_gaps_front 21 k C fr' y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 fold d r2 m x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 m) in *.
 pose proof (gapAdj_le fr' w) as Adj.
 assert (AF:afterGaps fr' w=FE).
 { destruct Ph as [(_ & ->)|(_ & -> & Wp)];[reflexivity|]. destruct w;[inversion Wp|reflexivity]. }
 rewrite AF in Mg3.
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-gapAdj fr' w<=limit P+P+2+m/2) by (clear -Y5 Wy Yhi Wm Adj;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 subst uu. rewrite Eh in Low,Up.
 split;[exact Eh|].
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy Adj W4;lia]|clear -Y3 W4;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy Wm Adj W4;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
