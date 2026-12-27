(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e224_to_e483_uniform
 e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e26_to_e485_digits e272_to_e501_sheet e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e289_to_f80_f31_ten e30_to_e40_chk
 e313_to_e593_input e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_e523_paid
 e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit
 e512_to_e595_gate e51_to_e111_item e51_to_e93_frz e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e549_to_i12_two e557_to_e557_band
 e558_to_h89_step e565_to_exv_law e577_to_h36_gate e586_to_e762_edge e629_to_e636_short e630_to_e674_lift e644_to_e648_wide e648_to_x93_return
 e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom
 e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e74_to_e196_spill e84_to_e714_step f14_to_v07_marg
 f14_to_v16_word f17_to_h93_rows m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i24_pair.
Import Individual62 lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e105_skel lin3e107_skel
 lin3e107_sweep lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e723_word
 lin3e723_train lin3e723_intro lin3e93_sweep.
Local Opaque p4 BQ vfrzX vmk vend.
Lemma frozen_plain r X q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=frzroom KV p<=64*X)%Z ->
 bchkV p g=true -> margin r X KV 0 q 1 s ->
 exists a,vfrzX s p g=Some a /\ margin r X KE 1 (q-1) 5 a.
Proof.
 intros Pos A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KV,0,q,1)=Some (KE,1,q-1,5)) by reflexivity.
 destruct (vfrzX_mg KV Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,frzM in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma train_any r P h q s :
 (1<=r)%Z -> wideEnough P q -> margin r (p4 (Pnx P)) KE h q 5 s ->
 exists u,vtrain s (dtsN (2*P+2))=Some u /\
 margin r (p4 (Pnx P)) KE h (q+(2*P+2)) 2 u.
Proof.
 intros Pos D H. destruct (upper_cost _ _ D) as ([A B] & C).
 destruct D as (L & Q & _).
 set (j:=2*P+1). assert (J:j<=Pnx P) by (unfold j,Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(lia)) as Y.
 assert (G:(BQ q<=Z.of_N (6*LpF j))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price j ltac:(unfold j;lia)). fold j in A. lia. }
 destruct (bank_marker r _ KE h q 5 s (6*LpF j)%N ltac:(lia) (Z.le_trans _ _ _ A B)
    Y Q ltac:(discriminate) H G (proj2 (six_bound _ _ J))) as (a & E & V).
 rewrite six_res in V. replace (2*P+2) with (S j) by (unfold j;lia).
 cbn [dtsN vtrain]. rewrite E. replace (q+S j) with (S q+j) by lia.
 exact (scale_six r (Pnx P) KE h j ltac:(lia) ltac:(lia) ltac:(discriminate)
   J (S q) a ltac:(lia) ltac:(unfold j;lia) V).
Qed.
Lemma false_any r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X K1 h (q+2) (rN g) a.
Proof.
 intros Pos A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (KE,h,q,2) false (rN g)=Some (K1,h,2+q,rN g)) by reflexivity.
 destruct (vend_mg KE Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+2) with (2+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Theorem word_plain r P q s g :
 (1<=r)%Z -> ChSz P -> wideEnough P q -> 65<=q -> priceB P g ->
 margin r (p4 (Pnx P)) KV 0 q 1 s ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\
  margin r (p4 (Pnx P)) K1 1 (q+2*P+3) (residueB P g) a.
Proof.
 intros Pos Word W Q65 Band H.
 assert (XY:pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P).
 { destruct s as [[[j Hd] y] I]. destruct H as [(-> & _) _].
   cbn [pX bnX kOf isV]. split;[lia|reflexivity]. }
 destruct XY as [X Y].
 destruct (upper_cost _ _ W) as ([L U] & C).
 pose proof W as (M & Q & D).
 assert (A:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ A) as F.
 pose proof (room_frozen P M) as T.
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 destruct (frozen_plain r _ q (2*P+3) s g Pos F Q ltac:(lia) ltac:(lia) Check H) as (v & E & J).
 assert (W1:wideEnough P (q-1)).
 { unfold wideEnough in *. split;[lia|]. split;lia. }
 destruct (train_any r P 1 (q-1) v Pos W1 J) as (u & R & G).
 pose proof (small_cost (2*P+1) (q+(2*P+2)) ltac:(lia) D) as B.
 assert (D1:q-1+(2*P+2)<=limit (2*P+1)) by (clear -D;lia).
 pose proof (small_cost (2*P+1) (q-1+(2*P+2)) ltac:(lia) D1) as B1.
 destruct (false_any r _ 1 (q-1+(2*P+2)) u (g-frozenCost P)%N Pos F ltac:(lia) (Z.le_trans _ _ _ B1 U)
   ltac:(lia) G) as (a & Z0 & K).
 exists a. split.
 - cbn [vobjX]. rewrite E,X,Y,R. exact Z0.
 - replace (q+2*P+3) with (q-1+(2*P+2)+2) by lia. exact K.
Qed.
End lin3i24_pair.

Module lin3i24_link.
Import Individual62 lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e714_step lin3e714_train lin3e718_object lin3f17_item
 lin3f10_guard lin3f23_read lin3e723_train lin3e707_cost lin3f27_link lin3e93_sweep lin3i24_pair.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Theorem pair_plain mg P y g q s :
 rOK mg -> 128<=P -> lin3h97_link.pairOK P y g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P FE q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+1) (Pnx P) F1 (q+3*P+7) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 unfold frontAt in H. cbn [fK fH] in H.
 destruct (lin3f17_item.paid_train mg KE 0 R1 ltac:(discriminate) P q s L Q64 ltac:(lia) H) as (a & Tr & Va).
 unfold lin3f17_item.creditG in Va.
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 destruct (bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P+1) a y KV 0 (3+(q+P+1))
   ltac:(clear - R1;lia) ltac:(clear - S0 Ya Yb;lia) ltac:(clear - Y1;lia) ltac:(clear - L Q64;lia) ltac:(discriminate) E ltac:(clear - S0 Ya;lia) ltac:(clear - Y1 Yb;lia) eq_refl)
    as (b & O & F).
 rewrite Yr in F. replace (3+(q+P+1)) with (q+P+4) in F by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:wideEnough P (q+P+4)) by (unfold wideEnough;lia).
 destruct (word_plain (mg+1) P (q+P+4) b g ltac:(lia) Ch WE ltac:(lia) Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O') (lin3f79_base.vobjXC_okL _ _ _ X))|].
 split;[unfold frontAt;cbn [fK fH];replace (q+3*P+7) with (q+P+4+2*P+3) by (clear;lia);exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),lin3h97_link.frozen_view. reflexivity.
Qed.
End lin3i24_link.

Module lin3i24_root.
Import lin3b2_rle lin3e20_zone lin3e525_tick lin3e671_law lin3e223_place lin3e35_kap lin3f10_guard lin3e714_reserve lin3e714_train lin3e786_fields
 lin3e38_lvl lin3e786_switch lin3e668_law lin3e93_sweep lin3e557_fields lin3e720_land lin3e720_law lin3e722_place lin3e722_price lin3e724_save
 lin3e724_origin lin3e39_sz lin3e42_fast.
Local Opaque lin3e699_pin.measured lin3e716_iter.rearAfter lin3e653_start.horizonX lin3e712_rest.previousGaps lin3e699_guard.lastTurn
 lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Lemma third_slots k C :
 let u:=S (finalCall C) in let P:=upperP k in
 6<=k -> 12<=C -> C mod 4=3 ->
 slots k C=(S (S (rootAge u)),sixGap P,Some (placed k u),Some (merged k u)).
Proof.
 intros u P K L H. rewrite (third_phase k C L H). fold u. unfold placed,merged. exact (request_fields k u K).
Qed.
Lemma third_facts k C :
 let u:=S (finalCall C) in let P:=upperP k in
 6<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 128<=P /\ lin3h97_link.pairOK P (placed k u) (merged k u).
Proof.
 intros u P K F L12 H.
 assert (R:RegA P) by exact (regA_PL k 1 ltac:(lia)).
 assert (D:P mod 4=0).
 { apply Nat.Lcm0.mod_divide. exists (PK k+2). unfold P,upperP,Pnx. lia. }
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1;change (976<=P) in F1;lia).
 destruct (three_prices k C K F L12 H) as (Xa & Yb & _).
 destruct (last_dates C L12 H) as (D2 & CE).
 assert (V:4*u+7<C).
 { clear -CE. unfold rootAge in CE. fold u in CE. lia. }
 pose proof (return_price k C u K F V) as Rich.
 destruct (saved_price P _ _ _ R D Xa Yb Rich) as [Pb Rb].
 split;[exact L|]. split;[exact (placement k C K F L12 H)|].
 split;[exact Pb|]. split;[exact (chPL k 1 ltac:(lia))|exact Rb].
Qed.
Local Opaque placed merged slots.
Local Transparent rootBottom.
Theorem third_bottom r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 6<=k -> 12<=C -> C mod 4=3 ->
 Z.to_nat (r-536870911)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin r X KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+3*P+7) 3 e /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 destruct (third_facts k C K F L12 H) as (L & Pair). fold u P in Pair.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 pose proof (lin3f23_read.lift_any r X P KE 0 q 3 s R0 X0 ltac:(unfold Pnx in Q;lia) A) as A1.
 destruct (lin3i24_link.pair_plain (r+1) P _ _ q s R1 L Pair ltac:(lia) Lim A1) as (obj & len & e & Run & End & Dn).
 exists obj,len,e. split;[exact Run|].
 split;[replace (r+2)%Z with (r+1+1)%Z by lia;exact End|].
 unfold rootBottom. cbv zeta. fold C. rewrite (third_slots k C ltac:(lia) L12 H). fold u.
 unfold lin3e716_fields.originalRear. fold P. exact (Dn _).
Qed.
End lin3i24_root.

Module lin3w07_rowp.
Import lin3e695_drop lin3e766_roll lin3e41_tow lin3b2_rle lin3e20_zone lin3e525_tick lin3e331_unit lin3f10_guard lin3e716_iter lin3e714_train
 lin3e725_tag lin3f17_row lin3e257_budget lin3e729_slots lin3f26_generic lin3f27_link lin3f55_rows.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX lin3e93_sweep.p4
 lin3e111_marg.BQ.
Definition pairSlot P (v:lin3e257_budget.fields) : Prop :=
 exists nn y g,v=(nn,sixGap P,Some y,Some g) /\ lin3h97_link.pairOK P y g.
Definition rowGuardP mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 let P:=dP d in let t:=m-u in let h:=u/2 in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+2) /\ 128<=P /\ linedUp d /\ 0<t /\
 paidOK d r u /\ midOK d r u /\ leanOK d r u /\
 row_guards d r u h t /\ pricesFit d r m c /\ afterGaps fr c<>FV /\ pairSlot P v /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=limit P.
Theorem row_link_pair mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuardP mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. unfold rowGuardP,rowGrow,midLow,rowFront,rowRuns,afterPasses in *. cbv zeta in G. fold P in G|-*.
 remember (m-u) as t eqn:Et.
 remember (savedCount d r u (u/2) t) as c eqn:Ec.
 destruct G as (R0 & R2 & L & Ln & Tp & Hp & Hm & He & Gd & [Len Tg] & Nv & (nn & y0 & g0 & Ev & Bg) & Lo & Mid & Hi).
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (gaps_front mg P fr _ q s R1 L Tg ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 destruct t as [|a];[inversion Tp|].
 cbn [midFront] in *.
 set (f:=match afterGaps fr c with F1=>true | _=>false end).
 assert (M1':lin3f17_row.rowAt mg P f (q+c-gapAdj fr c) 3 e1).
 { unfold f. unfold frontAt in M1. destruct (afterGaps fr c);[exact M1|exact M1|congruence]. }
 destruct (lin3f80_f26_generic.row_rewind_c d r u L Ln Hp Hm He mg u (u/2) (S a) R1 (le_n u) Gd f (q+c-gapAdj fr c) e1 ltac:(clear - Adj Et L Lo P Q;lia)
   ltac:(fold P;rewrite <-Ec;destruct f;(clear - Adj Hi L P Q;lia)) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. rewrite <-Ec in Sz.
 assert (Y:y+gapAdj fr c=q+S a*(P+3)+u/2+(if f then 1 else 0)) by (clear - Adj Et L Lo P Q Sz f;lia).
 destruct (lin3i24_link.pair_plain mg P y0 g0 y e2 R0 L Bg ltac:(destruct f;lia) ltac:(destruct f;lia) M2)
   as (o & l & e & Run & M & D).
 subst v.
 change (botMg (nn,sixGap P,Some y0,Some g0)) with 2%Z.
 change (botFront FE (nn,sixGap P,Some y0,Some g0)) with F1.
 do 3 eexists. exists (y+3*P+7).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run))|].
 split.
 { refine (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (lin3f27_link.p4_nonneg _) M).
   unfold rOK in R0. lia. }
 split;[destruct f;lia|].
 intro T. rewrite trailRuns_den,markers,D2.
 change (slotRuns P (nn,sixGap P,Some y0,Some g0) T) with (trailRuns [sixGap P] (runsA P (Some y0) (runsB P (Some g0) T))).
 rewrite D. reflexivity.
Qed.
Definition rowGuard3 mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 rowGuard2 mg d r u m v fr lo hi \/ rowGuardP mg d r u m v fr lo hi.
Theorem row_link3 mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuard3 mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P [G|G] Q H.
 - exact (lin3f80_f55_rows.row_link2 mg d r u m v fr lo hi q s G Q H).
 - exact (row_link_pair mg d r u m v fr lo hi q s G Q H).
Qed.
End lin3w07_rowp.

Module lin3v23_rowt.
Import lin3e39_sz lin3e723_intro lin3e766_roll lin3e41_tow lin3b2_rle lin3e20_zone lin3e525_tick lin3e331_unit lin3f10_guard lin3e716_iter
 lin3e714_train lin3e725_tag lin3e257_budget lin3e729_slots lin3e93_sweep lin3f27_link lin3f27_fold lin3f31_ten lin3f54_fee lin3f55_rows.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX p4 lin3e111_marg.BQ.
Definition wordSlot P (v:lin3e257_budget.fields) : Prop :=
 exists nn G g,v=(nn,G,None,Some g) /\ lin3e722_place.priceA P G /\ lin3e723_intro.priceB P g /\
  lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P g=3.
Definition tieSlot P a (v:lin3e257_budget.fields) : Prop :=
 (a=F1 /\ P mod 4=0 /\ wordSlot P v) \/ (a=F1 /\ P mod 4=0 /\ lin3w07_rowp.pairSlot P v) \/
 (a=FE /\ lin3w07_rowp.pairSlot P v).
Definition botFront4 fr (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 match a,b with None,Some _=>match fr with F1=>FV | _=>F1 end | _,_=>botFront fr v end.
Definition rowFront4 d r u m v fr := botFront4 (midFront fr (savedCount d r u (u/2) (m-u)) (m-u)) v.
Definition rowGuardT mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 let P:=dP d in let c:=savedCount d r u (u/2) 0 in
 m=u /\ rOK mg /\ rOK (mg+2) /\ 128<=P /\ pricesFit d r u c /\ tieSlot P (afterGaps fr c) v /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+c /\ hi+(c+u/2+3*P+10)+3<=limit P.
Theorem row_link_tie mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuardT mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront4 d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. unfold rowGuardT in G. cbv zeta in G. fold P in G.
 destruct G as (-> & R0 & R2 & L & [Len Tg] & TS & Lo & Mid & Hi).
 unfold rowGrow,rowFront4,rowRuns,afterPasses. rewrite Nat.sub_diag. cbn [midFront rearAfter]. fold P.
 remember (savedCount d r u (u/2) 0) as c eqn:Ec.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (R1':rOK (mg+1)) by (unfold rOK in *;lia).
 destruct (gaps_front mg P fr _ q s R1 L Tg ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 assert (X0:(0<=p4 (Pnx P))%Z) by (apply lin3f27_link.p4_nonneg).
 assert (Mm:(1<=mg+1<=mg+2)%Z) by lia.
 destruct TS as [(Ea & D4 & (nn & G0 & g0 & -> & Pa & Pb & Ch & Rb))|[(Ea & D4 & (nn & y0 & g0 & -> & Bg))|(Ea & (nn & y0 & g0 & -> & Bg))]];
  rewrite Ea in M1|-*.
 - destruct (lin3v23_word.word_alone1 mg P G0 g0 (q+c-gapAdj fr c) e1 R0 R1' L D4 Pa Pb Ch Rb ltac:(lia) ltac:(lia) M1)
     as (o & l & e & Run & M & D).
   do 3 eexists. exists (q+c-gapAdj fr c+2*P+8).
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|].
   split;[exact (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ Mm X0 M)|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers.
   change (slotRuns P (nn,G0,None,Some g0) T) with (trailRuns [G0] (runsB P (Some g0) T)).
   rewrite D. reflexivity.
 - destruct (lin3v23_word.pair_one1 mg P y0 g0 (q+c-gapAdj fr c) e1 R0 R1' L D4 Bg ltac:(lia) ltac:(lia) M1)
     as (o & l & e & Run & M & D).
   do 3 eexists. exists (q+c-gapAdj fr c+3*P+9).
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|].
   split;[exact (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ Mm X0 M)|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers.
   change (slotRuns P (nn,sixGap P,Some y0,Some g0) T) with (trailRuns [sixGap P] (runsA P (Some y0) (runsB P (Some g0) T))).
   rewrite D. reflexivity.
 - destruct (lin3i24_link.pair_plain mg P y0 g0 (q+c-gapAdj fr c) e1 R0 L Bg ltac:(lia) ltac:(lia) M1)
     as (o & l & e & Run & M & D).
   do 3 eexists. exists (q+c-gapAdj fr c+3*P+7).
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run)|].
   split;[exact (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ Mm X0 M)|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers.
   change (slotRuns P (nn,sixGap P,Some y0,Some g0) T) with (trailRuns [sixGap P] (runsA P (Some y0) (runsB P (Some g0) T))).
   rewrite D. reflexivity.
Qed.
Lemma front4_three mg d r u m v fr lo hi :
 lin3w07_rowp.rowGuard3 mg d r u m v fr lo hi -> rowFront4 d r u m v fr=rowFront d r u m v fr.
Proof.
 unfold rowFront4,rowFront. intros [G|G].
 - unfold rowGuard2 in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & Bg & _).
   remember (midFront fr (savedCount d r u (u/2) (m-u)) (m-u)) as a eqn:Ea. clear Ea.
   destruct v as [[[n G0] [y|]] [g|]];try reflexivity.
   unfold botGuard2,botGuard1,botGuard in Bg. destruct Bg as (-> & _). reflexivity.
 - unfold lin3w07_rowp.rowGuardP in G. cbv zeta in G.
   destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (nn & y & g & -> & _) & _). reflexivity.
Qed.
Definition rowGuard4 mg d r u m (v:lin3e257_budget.fields) fr lo hi :=
 lin3w07_rowp.rowGuard3 mg d r u m v fr lo hi \/ rowGuardT mg d r u m v fr lo hi.
Theorem row_link4 mg d r u m v fr lo hi q s :
 let P:=dP d in
 rowGuard4 mg d r u m v fr lo hi -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (rowFront4 d r u m v fr) q' e /\
  q<=q'<=q+rowGrow d r u m /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P [G|G] Q H.
 - rewrite (front4_three mg d r u m v fr lo hi G).
   exact (lin3w07_rowp.row_link3 mg d r u m v fr lo hi q s G Q H).
 - exact (row_link_tie mg d r u m v fr lo hi q s G Q H).
Qed.
Fixpoint rowsOK4 mg P fr lo hi (ws:list rowD) : Prop :=
 match ws with
 | []=>True
 | (d,r,u,m,v)::ws'=>dP d=P /\ rowGuard4 mg d r u m v fr lo hi /\
    rowsOK4 (mg+botMg v)%Z (Pnx P) (rowFront4 d r u m v fr) lo (hi+rowGrow d r u m) ws'
 end.
Fixpoint rowsFront4 fr (ws:list rowD) :=
 match ws with []=>fr | (d,r,u,m,v)::ws'=>rowsFront4 (rowFront4 d r u m v fr) ws' end.
Theorem rows_link4 ws : forall mg P fr lo hi q s,
 rowsOK4 mg P fr lo hi ws -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (rowsMg mg ws) (liftP (length ws) P) (rowsFront4 fr ws) q' e /\
  q<=q'<=q+rowsGrow ws /\
  forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P fr lo hi q s G Q H.
 - exists (fun x:side=>x),0,s,q. cbn [rowsMg length liftP rowsFront4 rowsGrow rowsRuns].
   split;[exact (lin3f79_base.vtrainC_okL _ _ _ (eq_refl:vtrain s []=Some s))|]. split;[exact H|]. split;[lia|]. intro T. reflexivity.
 - cbn [rowsOK4] in G. destruct G as (EP & G & Rest). subst P.
   destruct (row_link4 mg d r u m v fr lo hi q s G Q H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & D1).
   destruct (IH _ _ _ _ _ q1 e1 Rest ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & D2).
   exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [rowsMg length liftP rowsFront4 rowsGrow rowsRuns].
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[lia|].
   intro T. rewrite D1,D2. reflexivity.
Qed.
Lemma rows_rOK4 ws : forall mg P fr lo hi,rowsOK4 mg P fr lo hi ws -> rOK mg -> rOK (rowsMg mg ws).
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P fr lo hi G R;cbn [rowsMg];[exact R|].
 cbn [rowsOK4] in G. destruct G as (_ & G & Rest).
 apply (IH _ _ _ _ _ Rest).
 assert (R2:rOK (mg+2)) by (destruct G as [[(_ & R2 & _)|(_ & R2 & _)]|(_ & _ & R2 & _)];exact R2).
 pose proof (botMg_bound v). unfold rOK in *. lia.
Qed.
Definition rowsLink4 mg P fr lo hi (ws:list rowD) fo : Prop :=
 (rOK mg -> rOK (rowsMg mg ws)) /\
 forall q s,lo<=q<=hi -> frontAt mg P fr q s ->
  exists obj len e q',lin3f79_base.StepOKL s obj len e /\
   frontAt (rowsMg mg ws) (liftP (length ws) P) fo q' e /\
   q<=q'<=q+rowsGrow ws /\
   forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Lemma rows_link_of4 ws mg P fr lo hi : rowsOK4 mg P fr lo hi ws -> rowsLink4 mg P fr lo hi ws (rowsFront4 fr ws).
Proof.
 intro G. split;[exact (rows_rOK4 ws mg P fr lo hi G)|].
 intros q s Q H. exact (rows_link4 ws mg P fr lo hi q s G Q H).
Qed.
End lin3v23_rowt.

Module lin3v09_root.
Import lin3e221_loop lin3e540_touch lin3e20_asc lin3e41_tow lin3e570_row lin3e548_cut lin3e504_hist lin3e257_measured lin3e9_unit lin3e525_relay
 lin3e504_class lin3e323_land lin3e594_prefix lin3e664_solid lin3e669_origin lin3e669_align lin3e544_head lin3e525_tick lin3e578_move lin3e772_bounds
 lin3e8_arith lin3e34_tr lin3e672_lean lin3e548_count lin3e525_plan lin3e15_ucls lin3e20_zone lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index
 lin3e573_order.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow
 lin3e653_start.horizonX lin3e653_start.horizonY rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg KR AP afterLean behindLean lin3e675_turn.canTurn
 lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Definition occupiedPrice k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 C mod 2=1 /\ mergeRange (dP d) (ue (dcl d)) (valueAt d r C (markerAt 2 C)).
Lemma root_room n C :
 let k:=level n in 6<=k -> lin3e548_cut.firstOver k C -> lin3e578_move.roomAt n C.
Proof.
 intros k K F. assert (Z0:0<C) by (pose proof (bottom_age k C K F);lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(fold k;lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 replace (S (C-1)) with C in Room by lia. exact Room.
Qed.
Local Transparent rootShape lin3e558_idle.rootStock.
Lemma walk_tail C x w R pre B post T :
 runsZ C w R=runsZ C pre B -> walks C x pre B post T -> walks C x w R post T.
Proof.
 intros E W X G s m A F V l L. unfold Arr,denZ at 1. rewrite E. exact (W X G s m A F V l L).
Qed.
Local Opaque walks.
Local Transparent atDate.
Lemma root_cash k C : 6<=k -> rowIn (lowD k 3) (lin3e504_hist.due k 0) C=atDate k C.
Proof. intro K. rewrite bottom_cash by exact K. rewrite amount_at. unfold atDate. reflexivity. Qed.
Local Opaque atDate.
Lemma root_room' n C :
 let k:=level n in 6<=k -> lin3e548_cut.firstOver k C -> lin3e525_relay.roomAt n C.
Proof.
 intros k K F. pose proof (root_room n C K F) as Rm.
 unfold lin3e578_move.roomAt in Rm. unfold lin3e525_relay.roomAt. exact Rm.
Qed.
End lin3v09_root.

Module lin3v12_slot.
Import lin3e230_tight lin3e42_fast lin3e9_unit lin3e227_upper lin3e34_tr lin3e230_cost lin3e9_inv lin3e35_hcr lin3e127_toti lin3e288_reserve
 lin3e93_sweep.
Local Opaque thirdGap save lin3e39_inst.lamT lin3e39_inst.kapT lin3e108_end.UKg KR AP.
Lemma large_any P x G a :
 RegA P -> rich P G -> (0<=a)%Z -> (x<=AP P)%Z ->
 (MRof P x<=Z.of_N (hold P G a)-4)%Z.
Proof.
 intros R H L B.
 pose proof (cost_merge P 0 R ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia)) as M.
 unfold rich in H. rewrite p4_eq in H,M.
 assert (Eq:(MRof P x=MRof P 0+128*4^Z.of_nat P*x)%Z).
 { unfold MRof. ring. }
 rewrite Eq. unfold hold,gz.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 rewrite (AP_R P (proj1 R)) in B. pose proof (pow4_L P) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 set (X:=(4^Z.of_nat P)%Z) in *. nia.
Qed.
End lin3v12_slot.

Module lin3x05_one.
Import lin3e221_loop lin3e549_bounds lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e42_fast lin3e504_hist lin3e257_measured
 lin3e671_law lin3e594_prefix lin3e669_origin lin3e669_align lin3e669_entry lin3e558_quiet lin3e525_tick lin3e577_tick lin3e578_move lin3e34_tr
 lin3e668_law lin3e525_plan lin3e259_index lin3e573_order lin3v09_root lin3e288_reserve lin3e772_bounds lin3v12_slot lin3e716_rear lin3e716_fields
 lin3e720_land lin3e720_second lin3e735_fee lin3e505_pay lin3e786_switch lin3e786_fields.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile
 rowFund lin3e540_touch.atDate lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker
 lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e675_turn.canTurn lin3e675_zero.fitsRow
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit slots.
Local Transparent lin3e668_wrap.extended.
Definition occBottom k U :=
 let C:=S (rootDate k) in let '(_,G,a,b):=slots k C in originalRear k G a b (secondOut k C U).
Lemma root_large k : 6<=k -> 12<=rootDate k.
Proof.
 intro K. destruct (final_bounds k _ K (root_date k K)) as [_ [J _]]. unfold callDate in J. lia.
Qed.
End lin3x05_one.

Module lin3x05_carry.
Import Individual62 lin3e20_zone lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e525_tick lin3e669_origin lin3e27_geo lin3e504_update
 lin3e720_land lin3e724_origin lin3e668_law lin3e257_forget lin3e505_pay lin3e548_cut lin3e288_reserve lin3e504_hist lin3e259_index lin3e549_error
 lin3e549_fee lin3e549_gate lin3e549_second lin3e549_bounds lin3e595_gate lin3e595_mass lin3e557_band lin3e557_fields lin3e507_seq lin3e582_route
 lin3e229_hit lin3e258_forecast lin3e570_row lin3e551_gap lin3e556_head lin3e720_law lin3e93_sweep lin3e255_tick lin3e534_land lin3e549_four
 lin3e553_scan lin3e578_head lin3e516_origin lin3e507_bill lin3e39_link lin3e271_full lin3e546_order lin3e38_k2 lin3e42_fast lin3e717_cap lin3x05_slot
 lin3e38_fin lin3e530_ledger lin3e437_six lin3e554_source lin3e230_cost lin3e288_class.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma call_date C : 12<=C -> C mod 4=3 -> C=callDate (S (finalCall C)).
Proof.
 intros L M. unfold callDate,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma pay_floor k C m : 6<=k -> m<=C -> 2<=C -> (0<=exitPay k C m)%Z.
Proof.
 intros K M L. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). apply floor_root;lia.
Qed.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token lin3e257_exit.exitR.
Lemma over_ready k u G :
 6<=k -> firstOver k (callDate u) -> rich (upperP k) G -> cycleReady (lowD k 3) (core0 k u) G.
Proof.
 intros K F T. pose proof (proj1 F (callDate u-1) ltac:(unfold callDate;lia)) as L.
 split;[apply root_ok;lia|]. split;[exact (regA_PL k 1 ltac:(lia))|].
 split;[apply (priced_cycle k u (callDate u-1) ltac:(lia));[unfold callDate;lia|exact L]|].
 rewrite <-core0_next. split;[|exact T].
 destruct (markers_four (S (S u))) as (I & J & M & N).
 destruct (cycle_payments lam2 (kap2K k) (due k 0) ltac:(unfold lam2;lia) (4*S u+3) (2*S u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold payable4. cbv zeta.
 change (0<=reG lam2 (kap2K k) (core0 k (S u)) /\ 0<=rbG lam2 (kap2K k) (core0 k (S u))<=M2K k /\
    0<=rcG lam2 (kap2K k) (core0 k (S u)) /\ 0<=rdG lam2 (kap2K k) (core0 k (S u)))%Z.
 unfold core0. rewrite <-A,<-B,<-C,<-D. set (R:=callDate u-1) in *.
 assert (ER:R=4*S (S u)+2) by (unfold R,callDate;lia).
 replace (S (4*S u+3)) with (4*S (S u)) by lia.
 split;[exact (proj1 (dated_bounds k (4*S (S u)) R (S (2*S u+1)) ltac:(lia) ltac:(lia) L ltac:(lia)))|].
 replace (S (4*S (S u))) with (4*S (S u)+1) by lia.
 split;[exact (dated_bounds k (4*S (S u)+1) R (S (S (2*S u+1))) ltac:(lia) ltac:(lia) L ltac:(lia))|].
 replace (S (4*S (S u)+1)) with (4*S (S u)+2) by lia.
 split;[exact (proj1 (dated_bounds k (4*S (S u)+2) R (S (S (2*S u+1))) ltac:(lia) ltac:(lia) L ltac:(lia)))|].
 unfold passAt. rewrite starting_at by lia.
 change (0<=exitPay k (S (4*S (S u)+2)) (S (S (S (2*S u+1)))))%Z. apply pay_floor;lia.
Qed.
Local Opaque lin3e257_budget.localNext lin3e257_gate.scaleR lin3h15_e504_hist.due normalGap lin3e257_gate.outR thirdGap lin3e257_div.bill
 lin3h16_e507_seq.fee save lowD hold.
Local Transparent lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token lin3e257_exit.exitR.
Theorem over_amount k u :
 let P:=upperP k in let d:=rootAge u in
 6<=k -> firstOver k (callDate u) ->
 further P (exitPay k (callDate u) (S (S d))) (fee k d) (merged k u)=lin3e570_row.rowIn (secondD k) (initialUpper k) u.
Proof.
 intros P d K F. set (G:=Z.to_N (normalGap k u)).
 assert (U:4*u+7<callDate u) by (unfold callDate;lia).
 pose proof (return_price k (callDate u) u K F U) as Rt.
 assert (N0:(0<=normalGap k u)%Z).
 { destruct Rt as ((A & _) & _). pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k))). lia. }
 assert (Rich:rich (upperP k) G).
 { pose proof Rt as ((Lo & _) & _). unfold rich,G. rewrite Z2N.id by exact N0. refine (Z.le_trans _ _ _ _ Lo).
   unfold Pnx. rewrite !p4_eq. replace (Z.of_nat (4*upperP k+8))%Z with (Z.of_nat (upperP k)+Z.of_nat (upperP k)+(Z.of_nat (upperP k)+Z.of_nat (upperP k)+8))%Z by lia.
   rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)).
   change (4^8)%Z with 65536%Z. nia. }
 pose proof (forecast_mass (lowD k 3) (due k 0) (4*u+3) (2*u+1) G ltac:(lia) (over_ready k u G K F Rich)) as B.
 rewrite as_upper,root_mass in B. unfold secondMass in B.
 replace (Z.of_N G) with (normalGap k u) in B by (unfold G;rewrite Z2N.id by exact N0;reflexivity).
 rewrite Z.sub_diag,Z.mul_0_r,Z.add_0_r in B.
 rewrite <-root_forecast in B by lia.
 transitivity (rootSend k u G).
 - pose proof (request_fields k u ltac:(lia)) as Q. cbv zeta in Q. fold P d G in Q.
   assert (E:lin3e258_forecast.emit (lowD k 3) (due k (callDate u),expected k u)=rootSend k u G).
   { set (v0:=(markerAt 2 (launch u),G,@None N,@None N)).
     assert (R3:atR (lowD k 3) 3 (due k (launch u),v0)=(due k (callDate u),expected k u)).
     { rewrite (surjective_pairing (atR (lowD k 3) 3 (due k (launch u),v0))). f_equal.
       replace (callDate u) with (S (S (S (launch u)))) by (unfold callDate,launch;lia).
       rewrite !due_step by lia. reflexivity. }
     rewrite <-R3. reflexivity. }
   rewrite <-E,Q. unfold further,merged,lin3h15_e505_pay.exitPay,emit. fold d P. change (dP (lowD k 3)) with P. reflexivity.
 - rewrite (lin3e572_frame.input_second k).
   pose proof (recover_price _ _ _ (regular_mass k u ltac:(lia))) as R1. pose proof (recover_price _ _ _ B) as R2.
   exact (eq_trans (eq_sym R2) R1).
Qed.
Local Transparent lin3e257_budget.localNext lin3e257_gate.scaleR lin3h15_e504_hist.due normalGap lin3e257_gate.outR thirdGap lin3e257_div.bill
 lin3h16_e507_seq.fee save lowD hold.
Theorem over_third k u :
 6<=k -> firstOver k (callDate u) -> (0<=thirdGap (upperP k) (merged k u))%Z.
Proof.
 intros K F. set (d:=rootAge u). assert (U:4*u+7<callDate u) by (unfold callDate;lia).
 pose proof (return_price k (callDate u) u K F U) as Rt.
 pose proof (proj1 F (2*d+2) ltac:(unfold callDate,d,rootAge;lia)) as L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=exitPay k q m<=M2K k)%Z).
 { intros q m Q M. exact (actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d) d ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as A0.
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B0.
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat (upperP k))%Z in M.
 unfold merged. cbv zeta. fold d. apply rich_gap;[exact (regA_PL k 1 ltac:(lia))| |exact (proj1 A0)|lia].
 pose proof Rt as ((Lo & _) & _). pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k))).
 unfold rich. rewrite Z2N.id by lia. refine (Z.le_trans _ _ _ _ Lo).
 unfold Pnx. rewrite !p4_eq. replace (Z.of_nat (4*upperP k+8))%Z with (Z.of_nat (upperP k)+Z.of_nat (upperP k)+(Z.of_nat (upperP k)+Z.of_nat (upperP k)+8))%Z by lia.
 rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)).
 change (4^8)%Z with 65536%Z. nia.
Qed.
Lemma lam_low k : (2<=dlam (lowD k 3))%Z.
Proof. change (2<=lam2)%Z. unfold lam2. lia. Qed.
Local Opaque lin3e257_budget.localNext lin3e257_gate.scaleR lin3h15_e504_hist.due lin3e257_gate.outR thirdGap lin3e257_div.bill lin3h16_e507_seq.fee
 save lowD hold train_cost lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token lin3e257_exit.exitR lin3e530_ledger.passAt.
Theorem over_token k u :
 let P:=upperP k in let d:=rootAge u in
 6<=k -> lin3e257_div.token P (exitPay k (callDate u) (S (S d))) (fee k d)=(normalGap k (S u)+2)%Z.
Proof.
 intros P d K. set (G:=Z.to_N (normalGap k u)).
 destruct (lin3e549_field.fields_cycle (lowD k 3) (due k 0) (4*S u+3) (2*S u+1) G (lam_low k) ltac:(lia)) as (_ & T & _).
 set (v0:=(markerAt 2 (launch u),G,@None N,@None N)).
 assert (Z0:lin3e549_field.cycleInput (lowD k 3) (due k 0) (4*S u+3) (2*S u+1) G=(due k (launch u),v0)).
 { unfold lin3e549_field.cycleInput,v0,launch. rewrite (proj1 (markers_four (S (S u)))),<-(starting_at k (4*S (S u)) ltac:(lia)).
   replace (S (4*S u+3)) with (4*S (S u)) by lia. replace (S (2*S u+1)) with (2*S (S u)) by lia. reflexivity. }
 rewrite Z0 in T.
 assert (R3:atR (lowD k 3) 3 (due k (launch u),v0)=(due k (callDate u),expected k u)).
 { rewrite (surjective_pairing (atR (lowD k 3) 3 (due k (launch u),v0))). f_equal.
   replace (callDate u) with (S (S (S (launch u)))) by (unfold callDate,launch;lia).
   rewrite !due_step by lia. reflexivity. }
 rewrite R3 in T. pose proof (request_fields k u ltac:(lia)) as Q. cbv zeta in Q. fold P d G in Q. rewrite Q in T.
 unfold normalGap,core0. rewrite Z.sub_add. exact T.
Qed.
Local Transparent lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_exit.exitR lin3e530_ledger.passAt lin3e257_budget.localNext lin3e257_gate.scaleR lin3h15_e504_hist.due lin3e257_gate.outR thirdGap
 lin3e257_div.bill lin3e257_div.token lin3h16_e507_seq.fee save lowD hold train_cost.
Theorem slots_next k C :
 let u:=S (finalCall C) in
 12<=C -> C mod 4=3 -> slots k (S C)=(markerAt 2 (S C),Z.to_N (normalGap k (S u)),None,None).
Proof.
 intros u L M. unfold slots. cbv zeta. rewrite tail_phase by lia.
 replace (S C mod 4) with 0 by (pose proof (Nat.div_mod C 4 ltac:(lia));pose proof (Nat.div_mod (S C) 4 ltac:(lia));pose proof (Nat.mod_upper_bound (S C) 4 ltac:(lia));lia).
 rewrite (final_next C L M). fold u.
 assert (E:launch (S u)=S C).
 { pose proof (call_date C L M) as D. fold u in D. unfold callDate in D. unfold launch. clearbody u. lia. }
 rewrite E. reflexivity.
Qed.
End lin3x05_carry.

Module lin3x05_three.
Import lin3e221_loop lin3e549_bounds lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e38_lvl lin3e437_six lin3e554_source
 lin3e650_second lin3e548_cut lin3e659_bound lin3e504_hist lin3e257_measured lin3e9_unit lin3e323_base lin3e671_law lin3e504_class lin3e323_land
 lin3e594_prefix lin3e664_solid lin3e664_prefix lin3e669_origin lin3e669_align lin3e673_free lin3e558_quiet lin3e544_head lin3e525_tick lin3e772_index
 lin3e8_arith lin3e34_tr lin3e672_lean lin3e668_law lin3e38_sz lin3e15_ucls lin3e20_zone lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index
 lin3e573_order lin3e658_lower lin3e665_early lin3e653_start lin3v09_root lin3e35_hcr lin3e127_toti lin3e772_bounds lin3e716_rear lin3e716_turn
 lin3e716_iter lin3e716_fields lin3e720_law lin3e505_pay lin3e730_pass lin3e786_switch lin3e786_fields lin3v12_mid lin3e774_residue lin3e774_land
 lin3e720_second lin3x05_slot lin3x05_one lin3e695_edge lin3e695_low lin3e695_line lin3e549_second.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e642_pay.visits_left
 lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX
 horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen lin3e661_place.installed wideMarker lin3e108_end.UKg KR AP afterLean behindLean lin3e675_turn.canTurn
 lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e720_land.slots.
Local Transparent lin3e668_wrap.extended.
Definition mergePrice k C :=
 let d:=lowD k 3 in let x:=valueAt d (lin3e504_hist.due k 0) C (markerAt 2 C) in
 C mod 2=1 /\ mergesAt d x /\ (x<=AP (dP d))%Z.
Lemma root_digit k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 6<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 -> (valueAt d r C m mod mZ (dh d)=dc d)%Z /\ (0<=valueAt d r C m)%Z.
Proof.
 intros d r m K F Odd. pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m /\ 2*m=S C).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 split.
 - unfold d,r. rewrite bottom_price by lia. exact (proj2 (marker_class k (S C) m ltac:(lia) ltac:(lia)) ltac:(lia)).
 - destruct (bottom_ready k K) as [V _]. fold d r in V. pose proof (floor_value d r C m V ltac:(lia)) as X.
   pose proof (proj1 V) as (_ & _ & _ & LO & _). lia.
Qed.
Lemma inside_price k C : 6<=k -> lin3e548_cut.firstOver k C -> occupiedPrice k C -> mergePrice k C.
Proof.
 intros K F [Odd Rng]. destruct (root_digit k C K F Odd) as [D X].
 destruct (bottom_ready k K) as [V _]. pose proof V as (Lv & Reg & _).
 split;[exact Odd|]. split;[exact (inside_at _ _ Lv Reg D X Rng)|exact (below_ceiling _ _ _ Reg Rng)].
Qed.
Lemma middle_price k C :
 let d:=lowD k 3 in let x:=valueAt d (lin3e504_hist.due k 0) C (markerAt 2 C) in
 6<=k -> C mod 2=1 -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x) -> mergePrice k C.
Proof.
 intros d x K Odd M Gd. destruct (bottom_ready k K) as [V _]. pose proof V as (Lv & Reg & _). fold d in Lv,Reg.
 split;[exact Odd|]. split;[exact (middle_at d x Lv Reg M Gd)|].
 fold d x. rewrite (AP_R (dP d) Reg). pose proof (pow4_L (dP d)) as E. destruct M as [_ Hi]. unfold chargeAt in Hi.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia. change (scale (dP d)) with (4^Z.of_nat (dP d))%Z in Hi.
 pose proof (A_big _ Reg). pose proof (n_A _ Reg). lia.
Qed.
Lemma root_mid k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 6<=k -> lin3e548_cut.firstOver k C -> mergePrice k C ->
 midScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F (Odd & Mg & XA).
 destruct (bottom_ready k K) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 fold d r m in Mg,XA. fold P in XA. set (x:=valueAt d r C m) in *.
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(lia))|].
     exact (bottom_land k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_land k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. split;[exact (proj2 (root_digit k C K F Odd))|]. split;[exact Mg|].
   unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
Local Transparent rearAfter.
Theorem second_again k C U :
 let d:=secondD k in let r:=initialUpper k in let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 -> secondToll k=true ->
 exists w T,walks (dP d) (rowIn d r (S m)) [] (secondOut k C U) w T /\ runsZ (dP d) w T=secondOut k (S C) U.
Proof.
 intros d r m K F L12 Ph Toll. set (x:=horizonX k).
 destruct (final_bounds k C K F) as [J _]. fold m x in J.
 pose proof (computed_second k K) as X. fold x in X.
 destruct (proj1 (second_loss k x K X)) as (Lv & Pos & _ & (Low & _) & _).
 assert (V:viable d r) by exact (conj Lv (conj (regPL k 2 ltac:(lia)) (conj Pos Low))).
 pose proof (proj1 (proj2 (extend_second k x K X))) as A.
 pose proof (proj1 (toll_exact k C K F) Toll) as Pay. fold d r m x in Pay.
 pose proof (proj2 (first_iff d r x V A) (Pay (le_n_S _ _ J))) as Fit.
 pose proof (Nat.Div0.mul_div_le x 2) as Half.
 pose proof (keep_later d r x (x/2) 1 V eq_refl A (later_second k x K X) ltac:(lia)
   Fit (forced_fit _ _ _ A Fit) (second_marks k x K X)) as Ready.
 set (B:=rowBase k U). set (t:=S (m-x)). assert (E:x+t=S m) by (unfold t;lia).
 assert (E1:x+(m-x)=m) by lia.
 destruct (Ready t) as (M & G & Fc & Digit & Land). rewrite E in M,G,Fc,Digit,Land.
 assert (SC:savedCount d r x (x/2) t=wideMarker d r m) by (unfold t;cbn [savedCount];rewrite E1;reflexivity).
 rewrite SC in M,G.
 assert (OutE:secondOut k C U=trailRuns (passGaps d r (S m) (wideMarker d r m)) (rearAfter d r x (x/2) t B)).
 { unfold secondOut. rewrite Toll. reflexivity. }
 set (Q:=rearAfter d r x (x/2) t B) in *.
 assert (I:intact d r (S m) (wideMarker d r m)).
 { pose proof (proj1 (usable d r m V)) as Uh. pose proof (proj2 (usable d r m V)) as Us. exact (proj1 Us). }
 assert (Old:kept d r (S m) (wideMarker d r m) Q [(passGaps d r (S m) (wideMarker d r m),None,None)] Q).
 { split;[exact I|]. cbn [runsZ runsA runsB]. reflexivity. }
 destruct (turn_kept _ _ _ _ _ _ _ V A (second_lined k K) Land Old M G Fc Digit)
   as (Y & pre & T1 & post & Eq & Act & S0 & Out).
 exists post,T1. split.
 - refine (walk_tail (dP d) _ [] _ pre Y post T1 _ Act). rewrite <-Eq,OutE. cbn [runsZ runsA runsB]. reflexivity.
 - unfold secondOut. rewrite Toll. unfold secondTail. rewrite (final_next C L12 Ph). fold d r m x B.
   replace (S (S m-x)) with (S t) by (unfold t;lia). cbn [rearAfter]. fold Q. rewrite E,SC. exact Out.
Qed.
End lin3x05_three.
