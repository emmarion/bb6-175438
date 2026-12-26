From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e41_tow lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e664_prefix lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e707_token lin3e714_train lin3e716_iter lin3e725_tag lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f01_site lin3f03_guard lin3f10_guard lin3f16_older lin3f18_sweep lin3f27_fold lin3f27_link lin3f55_rows lin3i22_rear lin3r_rules lin3v08_fold lin3v15_turn lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_low lin3v23_rows lin3w07_low.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e41_tow lin3e223_place lin3e659_bound lin3e664_prefix lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3f16_older.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3e725_tag lin3f16_older.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f03_guard lin3f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3e707_token lin3f16_older lin3e696_law lin3e695_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e664_prefix lin3e725_tag lin3e786_switch lin3e668_law lin3f16_older.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f55_rows lin3f27_link lin3e659_bound lin3e716_iter lin3e664_prefix lin3e725_tag lin3f27_fold lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e725_tag lin3f27_link lin3v19_hbot.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP lin3f27_link.rowGrow.
Lemma base_limit n hh cb :
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> C<q -> cb<=4*PK k+9 -> baseH n hh+cb+3+2*P0K k+3*P+12<=limit P.
Proof.
 intros k q C P K7 Lt C0. unfold baseH. cbv zeta. fold k q C P.
 pose proof (turns_small n hh) as U1. fold k in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-C)<=P0K k+1) by lia.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 unfold limit. rewrite Nat.pow_2_r. clear -M1 M2 EP EK C0. clearbody P. rewrite EK in EP. subst P.
   revert M1 M2 C0. rewrite EK. clear. generalize (P0K k). intros;lia.
Qed.
Lemma low_grow k C :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 7<=k -> x<m -> rowGrow d r2 (S x) (S m)<=m/2+T*(P2+3)+x/2+3*P2+10.
Proof.
 intros P2 d r2 m x T K Xm.
 pose proof (plain_second k K) as Pl. fold d r2 in Pl.
 unfold rowGrow. change (dP d) with P2.
 replace (S m-S x) with (S (m-x-1)) by lia. cbn [savedCount].
 replace (S x+(m-x-1)) with m by lia.
 destruct (usable d r2 m (proj1 Pl)) as (Wm & _).
 assert (Hx:S x/2<=x/2+1).
 { pose proof (Nat.div_mod_eq (S x) 2). pose proof (Nat.div_mod_eq x 2).
   pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. }
 unfold T. replace (S (m-x)) with (S (S (m-x-1))) by lia.
 revert Wm Hx. generalize (wideMarker d r2 m),(S x/2),(m/2),(x/2),(m-x-1). intros. unfold P2,Pnx. nia.
Qed.
Definition lowaU (n:nat) := 0.
Definition lowbU n := let k:=level n in let P:=upperP k in 2*P+6.
Theorem head_unpaid n mode hh rc cb lo hi :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 7<=k -> 33<=cb<=4*PK k+9 -> childStopH n mode hh cb -> childRootH n rc cb ->
 secondToll k=false -> x mod 2=0 -> x<m ->
 lin3f55_rows.rowGuard2 21 d r2 (S x) (S m) v F1 lo hi -> lo<=4*P+45 -> limit P+P+2<=hi ->
 lin3v23_chain.childHead lowaU lowbU n mode hh rc cb (21+botMg v)%Z (rowFront d r2 (S x) (S m) v F1).
Proof.
 intros k q C P d r2 m x v K7 C0 Pass Root St Ev Xm G Lo Hi.
 unfold lin3v23_chain.childHead. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 pose proof (proj1 (proj2 Root)) as Rc. cbv zeta in Rc. fold k P in Rc.
 destruct (child_bottomH n mode hh rc cb U h a t g R Fb K7 C0 Pass Root Td Pay) as (_ & Lt & _).
 fold k q C in Lt.
 destruct (lin3w07_low.child_second_low n mode hh rc cb U h a t g R Fb lo hi K7 C0 Pass Root St Ev G Lo Hi Td Pay)
   as (Eh & e & y & obj & len & Run & M & (Yl & Yu) & I).
 fold k q C P d r2 m x v in M,Yl,Yu,I.
 rewrite Eh in Yl,Yu.
 pose proof (base_limit n hh cb K7 Lt (proj2 C0)) as BL. cbv zeta in BL. fold k P in BL.
 pose proof (low_grow k C K7 Xm) as LG. cbv zeta in LG. fold d r2 m x P in LG.
 split;[exact Eh|].
 exists e,y,obj,len.
 split;[exact Run|]. split;[pose proof (botMg_bound v);unfold rOK;lia|]. split;[exact M|].
 split.
 { unfold lin3v23_chain.low10R,lowaU,lowbU. cbv zeta. fold k P.
   split;[apply Nat.max_lub;[lia|clear -Yl Rc;lia]|clear -Yu BL LG Rc;lia]. }
 split;[clear -Yu LG;lia|exact I].
Qed.
Theorem child_step_genU n0 z mode hh rc cb lo hi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> 33<=cb<=4*PK k+9 -> 8*q+38<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=mode -> lin3f01_site.tailGuard n q mode ->
 childStopH n mode hh cb -> childRootH n rc cb ->
 secondToll k=false -> x mod 2=0 -> x<m ->
 lin3f55_rows.rowGuard2 21 d r2 (S x) (S m) v F1 lo hi -> lo<=4*P+45 -> limit P+P+2<=hi ->
 lin3v23_rows.childDec4 n z (rowFront d r2 (S x) (S m) v F1) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lowaU lowbU n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowaU lowbU n z hh rc cb.
Proof.
 intros n k q P C d r2 m x v Ek K4 Z1 Zc C0 Hh EP S2 RC Cs Guard Pass Root St Ev Xm G Lo Hi Dec Start Nx.
 assert (K7:7<=k) by lia.
 pose proof (head_unpaid n mode hh rc cb lo hi K7 C0 Pass Root St Ev Xm G Lo Hi) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lowaU lowbU n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3v23_rows.child_rows_dec4 lowaU lowbU n z hh cb (21+botMg v)%Z _ Ek ltac:(lia) LF Zc Dec) as Rows.
 pose proof (proj2 (proj1 (proj2 Root))) as Rc.
 exact (lin3v23_low.child_step_sizedR _ _ n0 z mode hh rc cb _ _ _ _ src Ek K4 Z1 (proj2 C0) ltac:(cbv zeta in Rc;unfold P,k,n in *;lia) Hh EP S2 RC Cs Guard
   Head Rows Start Nx).
Qed.
Theorem child_step_two2_unpaid n0 z lo hi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=2 -> C+3<=q ->
 secondToll k=false -> x mod 2=0 -> x<m ->
 lin3f55_rows.rowGuard2 21 d r2 (S x) (S m) v F1 lo hi -> lo<=4*P+45 -> limit P+P+2<=hi ->
 lin3v23_rows.childDec4 n z (rowFront d r2 (S x) (S m) v F1) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lowaU lowbU n z (19+4*q) (2*P+6) (2*PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowaU lowbU n z (19+4*q) (2*P+6) (2*PK k+4).
Proof.
 intros n k q P C d r2 m x v Ek K4 Z1 Zc EP S2 RC Cs Ta Sg Rfi C12 C2 Cq3 St Ev Xm G Lo Hi Dec Start Nx.
 assert (K7:7<=k) by lia.
 assert (Tg:lin3f01_site.tailGuard n q CrossTwo).
 { pose proof (lin3f03_guard.last_four n K7) as G0. cbv zeta in G0. fold k q in G0. rewrite Cs in G0.
   exact (G0 (lin3f03_guard.arith_four k q CrossTwo Ta)). }
 assert (U4:4<=turnsLeft (S n) (19+4*q)).
 { pose proof (lin3v15_turn.turns_four_any n z Ek) as U. unfold lin3v08_fold.uT in U. fold k q in U.
   unfold turnsLeft in *.
   refine (Nat.le_trans _ _ _ U (Nat.Div0.div_le_mono _ _ 2 _)). lia. }
 assert (PKb:422<=PK k).
 { destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). unfold PK. lia. }
 assert (C0:33<=2*PK k+4<=4*PK k+9) by lia. assert (C1:32<=2*PK k+4) by lia.
 assert (Hh:8*q+38<=2*(19+4*q)<=8*q+42) by lia.
 exact (child_step_genU n0 z CrossTwo (19+4*q) (2*P+6) (2*PK k+4) lo hi src Ek K4 Z1 Zc C0 Hh EP S2 RC Cs Tg
   (child_stop_two n K7 K4 Cs Ta U4 RC Sg) (child_root_twoH n (2*PK k+4) K7 Rfi C12 C2) St Ev Xm G Lo Hi Dec Start Nx).
Qed.
