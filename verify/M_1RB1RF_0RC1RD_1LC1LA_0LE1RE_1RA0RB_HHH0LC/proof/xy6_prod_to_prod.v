(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e213_to_e221_partial e224_to_e483_uniform e232_to_e493_land e234_to_h08_back e246_to_i25_sizes e259_to_i38_budget e289_to_f80_f31_ten
 e30_to_e40_chk e33_to_e115_p10 e343_to_e695_law e38_to_e579_speed e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e565_to_exv_law e585_to_e684_depth e586_to_e762_edge
 e601_to_zh2_arm e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series
 e714_to_x04_gap e715_to_v19_ctwo e725_space_to_space e734_to_i48_rear e735_to_xv5_poly e736_to_x05_slot e742_to_v05_band e74_to_e196_spill
 e756_to_i22_rear e772_to_xu8_three e774_to_xf2_cut e786_to_v10_fold e84_to_e714_step e84_to_zq_form e93_to_e612_life ex1_to_ya1_cond ex4_to_xf1_pass
 ex7_to_ya4_car2 exv_to_yb1_paid f02_to_zq_fold f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop f56_to_xe5_cut f78_to_f81_top i04_to_v06_grow
 i24_to_x05_three v19_to_w37_seed w14_to_w14_head xe2_to_xs4_rows xq3_to_ya4_car3 xs7_to_xw4_visit xv4_to_ya4_high0 xw1_to_xx7_cover xy4_to_zh5_dates.
From L3 Require lin3xy6_olds.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xy6_size.
(* The child's end size when its rows grow by ex more than the quiet rows (lin3xy6_olds.olds), whatever row three does, with 16 ex at most about the size
   of the top row. cap_more : the end's size stays under 27 top rows; win_more, facts_more : what the parent asks of the child's end. *)
Import lin3e668_law lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e93_sweep.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalCall := lin3e668_law.finalCall.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rearRows := lin3f34_entry.rearRows.
Local Notation baseH := lin3v19_hbot.baseH.
Local Notation upperP := lin3e223_place.upperP.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Local Transparent lin3f27_link.rowGrow lin3e668_law.finalCall.
Theorem cap_more lowa lowb n z hh rc cb ex t u r kd hd y :
 let k:=level n in let q:=lastTurn k in let P:=upperP k in let T:=dP (profile k (S z)) in
 k=z+7 -> 8*q+36<=2*hh -> cb<=4*PK k+9 -> rowsGrow (rearRows k z)+rc<=lin3xy6_olds.olds k z+6*P+18+ex -> 16*ex<=T+4000 ->
 lin3v17_cstep.WkI n z t u -> lin3v23_chain.endSizeR lowa lowb n hh rc cb t u r z kd hd y ->
 y<=27*T.
Proof.
 intros k q P T K Hh Cb Rc Ex WI (kind & N & TS & _ & _ & Hi).
 destruct TS as (s & p & rho & Rh & _ & Fr & _ & EN).
 fold k in Fr,EN,Hi.
 fold T in EN,Hi.
 destruct Fr as [Es Ep]. subst s p.
 assert (Ub:lin3e687_row.dbAt k z+19<=u /\ u+4<=lin3e584_plan.altitude k (S z)).
 { destruct WI as [Af|(_ & u' & -> & Af)];apply lin3v05_band.inner_closed in Af;fold k in Af;
    [destruct t|];(clear - Af k;lia). }
 destruct Ub as [Ulo Uhi].
 destruct (lin3v05_band.top_facts k z K) as (HF & HT1 & HT2 & _ & Hz & FL & _). cbv zeta in HF,HT1,HT2. fold T in HT1,HT2.
 pose proof (lin3v05_band.alt_closed k z) as HA. fold T in HA.
 assert (U2:2<=u) by (clear - Ulo k;lia).
 pose proof (lin3v05_end.tail_any t u r rho (lin3e584_plan.altitude k (S z)) (S (Pnx T)) U2 Rh) as ((_ & NU) & _).
 cbv zeta in NU. rewrite <-EN in NU.
 pose proof (lin3xy6_olds.old_cap n z K) as RG. cbv zeta in RG. fold k q P T in RG.
 pose proof (lin3x04_size.base_cap36 n z hh K Hh) as BC. cbv zeta in BC. fold k q P T in BC.
 destruct (lin3v06_coarse.dates_digits n z K) as (_ & CH & _). cbv zeta in CH. fold k in CH.
 assert (C12:4*finalCall (rootDate k)<=rootDate k).
 { unfold lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (rootDate k-12) 4) as D.
   revert D. generalize ((rootDate k-12)/4),((rootDate k-12) mod 4). intros. clear - D k q;lia. }
 assert (M2:finalCall (rootDate k)/2<=finalCall (rootDate k)) by (apply Nat.Div0.div_le_upper_bound;(clear - k;lia)).
 assert (EK:PK k=2*P0K k+2) by (unfold PK;(clear - k;lia)).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;(clear - k;lia)).
 assert (FP:4^(5+z)+1024*(2*P0K k+1)<=4^(5+z)*(2*P0K k+2)).
 { replace (4^(5+z)*(2*P0K k+2)) with (4^(5+z)+4^(5+z)*(2*P0K k+1)) by ring.
   apply Nat.add_le_mono_l. apply Nat.mul_le_mono_r. exact FL. }
 fold P in Hi. unfold Pnx in Hi,NU,RG. rewrite EK in Cb.
 set (C:=rootDate k) in *. set (m:=finalCall C) in *. set (x:=horizonX k) in *.
 set (W2:=S (m-x)*(4*P+8+3)) in *. set (RP:=(S (S q)-C)*(P+3)) in *. set (rg:=rowsGrow (rearRows k z)) in *. set (og:=lin3xy6_olds.olds k z) in *.
 set (bh:=baseH n hh) in *. set (A:=lin3e584_plan.altitude k (S z)) in *.
 set (FT:=4^(5+z)*(2*P0K k+2)) in *. set (F:=4^(5+z)) in *. set (p0:=P0K k) in *. set (x2:=x/2) in *. set (m2:=m/2) in *.
 clearbody W2 RP rg og bh A FT F p0 x2 m2 T m C.
 clear -Hi NU RG BC CH C12 M2 Cb Rc Ex FP HT2 HA Uhi Hz EP. lia.
Qed.
Theorem win_more lowa lowb n z hh rc cb ex kd hd y len :
 let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> Nat.even (S n)=false ->
 8*q+36<=2*hh<=8*q+42 -> cb<=4*PK k+9 -> rowsGrow (rearRows k z)+rc<=lin3xy6_olds.olds k z+6*P+18+ex -> 16*ex<=dP (profile k (S z))+4000 ->
 lin3v23_chain.childSizeR lowa lowb n z hh rc cb kd hd y len ->
 exists v,y=S v /\ lin3v17_lsize.handWin (S n) v.
Proof.
 intros k q P K Ev Hh Cb Rc Ex (t & u & r & WI & ES & _).
 destruct (lin3v23_size.child_floorR lowa lowb n z hh rc cb t u r kd hd y K Ev ltac:(fold k q;lia) WI ES) as (_ & Lo & Wl).
 pose proof (cap_more lowa lowb n z hh rc cb ex t u r kd hd y K ltac:(fold k q;lia) Cb Rc Ex WI ES) as Cap.
 cbv zeta in Wl,Cap. fold k in Wl,Cap.
 destruct y as [|v];[exfalso;lia|]. exists v. split;[reflexivity|].
 unfold lin3v17_lsize.handWin. cbv zeta.
 assert (LS:level (S n)=S k) by (unfold k,level;lia). rewrite LS.
 replace (S k-7) with (S z) by lia.
 replace (S v-1) with v in Wl by lia.
 split;[exact Wl|].
 destruct (lin3v05_band.top_facts k z K) as (_ & HT1 & _ & _ & _ & _ & P1 & _ & _ & E2). cbv zeta in HT1,E2.
 rewrite E2,P1. clear -Cap HT1. lia.
Qed.
Theorem facts_more lowa lowb n z hh rc cb ex :
 let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> Nat.even (S n)=false ->
 8*q+36<=2*hh<=8*q+42 -> cb<=4*PK k+9 -> rowsGrow (rearRows k z)+rc<=lin3xy6_olds.olds k z+6*P+18+ex -> 16*ex<=dP (profile k (S z))+4000 ->
 lin3v17_lopen.handFacts (S n) (lin3v23_chain.childSizeR lowa lowb n z hh rc cb).
Proof.
 intros k q P K Ev Hh Cb Rc Ex. unfold lin3v17_lopen.handFacts. cbv zeta.
 intros kd hd y len (t & u & r & WI & ES & LA).
 split;[destruct ES as (kind & N & _ & EKd & _);exact (lin3f83_class.endKind_kinds8 kind kd hd EKd)|].
 destruct (lin3v23_size.child_floorR lowa lowb n z hh rc cb t u r kd hd y K Ev ltac:(fold k q;lia) WI ES) as (_ & Lo & Wl).
 pose proof (cap_more lowa lowb n z hh rc cb ex t u r kd hd y K ltac:(fold k q;lia) Cb Rc Ex WI ES) as Cap.
 cbv zeta in Wl,Cap. fold k in Wl,Cap.
 destruct y as [|v];[exfalso;lia|]. exists v. split;[reflexivity|].
 replace (S v-1) with v in Wl by lia.
 assert (LS:level (S n)=S k) by (unfold k,level;lia). rewrite LS.
 destruct (lin3v05_band.top_facts k z K) as (_ & HT1 & _ & _ & Hz & _ & P1 & _ & _ & E2). cbv zeta in HT1,E2.
 pose proof (proj2 (lin3i25_sizes.level_far (S n) (S k-4))) as HFar. cbv zeta in HFar.
 pose proof (lin3i25_sizes.rowP_closed (Pnx (lin3e223_place.upperP (S k))) (S k-4)) as HR.
 pose proof (lin3v17_lsize.top_is_row (S k) (S z) ltac:(lia)) as HT.
 pose proof (lin3i25_sizes.exit_gap (S n)) as HE.
 destruct (lin3e226_space.exit_scale (S n)) as (CP1 & (_ & CP2) & (CP3 & _)).
 rewrite LS in HFar,HE.
 replace (S (S (S k-6))) with (S k-4) by (clear - K k;lia).
 change (lin3i25_sizes.rowP (Pnx (lin3e223_place.upperP (S k))) (S (S k-4)))
  with (Pnx (lin3i25_sizes.rowP (Pnx (lin3e223_place.upperP (S k))) (S k-4))).
 rewrite <-HR in HFar. clear HR. rewrite <-HT in *. clear HT.
 assert (EC:Pnx (lin3e223_place.upperP (S k))=32*P0K (S k)+72) by (unfold lin3e223_place.upperP,Pnx,PK;lia).
 set (T:=dP (profile k (S z))) in *. set (T1:=dP (profile (S k) (S (S z)))) in *.
 set (f:=lin3i25_sizes.farX (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (S k))) (S k-4)) in *.
 set (e:=lin3e226_space.exitSize (S n)) in *. set (C:=Pnx (lin3e223_place.upperP (S k))) in *.
 set (p1:=P0K (S k)) in *. set (p0:=P0K k) in *.
 assert (J:S k-4=z+4) by (clear - K k;lia). rewrite J in HFar.
 assert (Fv:S v+12<=f /\ f<=2*v /\ 8*T+20<=S v /\ 2*p0+5<=S v /\ 20<=v /\
   2*T1+9<=2+v+f /\ 2+v+f+5<=Pnx T1 /\ 10*C<=v).
 { unfold Pnx. clearbody T T1 f e C p1 p0. clear -Wl Cap HT1 P1 E2 HFar HE EC Hz. lia. }
 destruct Fv as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
 split.
 { split;[|exact F2]. split;[unfold lin3e240_guard.scales4;clear -F1 F2 F5;lia|].
   pose proof (lin3f81_top.p4_mono (S (S (S (S (S v))))) f ltac:(clear -F1;lia)) as M. rewrite !lin3f77_gap.p4_next in M.
   clear -M. lia. }
 split;[exact F6|]. split;[exact F7|].
 intros G b HG HB.
 pose proof (lin3v22_cap.entry_fit n ltac:(fold k;(clear - J K k;lia)) Ev) as HK. fold k p0 in HK.
 unfold lin3f81_top.lenAt in LA. fold k in LA. fold T in LA.
 assert (Hc:lin3e225_path.childP (S n)<=2*e).
 { unfold e. unfold lin3e225_path.childP in *. clear -CP1 CP2 CP3. lia. }
 pose proof (lin3f81_top.p4_mono (2*p0+5) (S v) F4) as M1.
 pose proof (lin3f81_top.p4_mono (PEof (Pnx T)) (S v) ltac:(unfold PEof,Pnx;clear -F3;lia)) as Mq.
 pose proof (lin3f81_top.p4_mono (S v+9) (f-3) ltac:(clear -F1;lia)) as M2.
 rewrite lin3f81_top.p4_nine in M2.
 replace (S v+7) with (S (S (S (S (S (S (S (S v)))))))) in LA by (clear;lia). rewrite !lin3f77_gap.p4_next in LA.
 pose proof (Z.pow_gt_lin_r 4 (Z.of_nat (S v)) ltac:(clear;lia) ltac:(clear - F5;lia)) as M3. rewrite <-lin3e93_sweep.p4_eq in M3.
 assert (HE2:e<=C) by (clear -HE;lia).
 rewrite (lin3f77_gap.p4_next v) in M1,Mq,M2,M3,HG.
 set (X:=lin3e93_sweep.p4 v) in *. set (Y:=lin3e93_sweep.p4 (f-3)) in *. set (Z0:=lin3e93_sweep.p4 (2*p0+5)) in *.
 set (Zq:=lin3e93_sweep.p4 (PEof (Pnx T))) in *. set (K0:=lin3f77_gap.entryK (S n)) in *.
 set (cp:=lin3e225_path.childP (S n)) in *.
 clearbody X Y Z0 Zq K0 cp. clear -LA HG HB HK M1 Mq M2 M3 Hc HE2 F8. lia.
Qed.
End lin3xy6_size.

Module lin3xy6_step.
(* The child step with the rows as maps of runs. B0 = the rows the entry passes (lin3xv4_entry.PassL), B = the rows the child walks (lin3xy6_walk.link,
   any one-row states inside), ex = the costs of the extra turns in them, at most a sixteenth of the exit size. The step ends with the size rcX;
   lin3xy6_size has the end's facts for it. Nothing is asked of row three.
   RowsB : what is asked of the rows; CrossB : the crossing for maps; step_B : the child step. *)
(* the cap with the costs of the extra turns *)
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap
 lin3e91_chain lin3e699_guard lin3e706_single lin3e706_join lin3e107_cfold lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_seed lin3e504_hist
 lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone
 lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_switch lin3e786_test lin3e137_cnt lin3e705_end lin3f18_sweep lin3e659_bound
 lin3e729_caller lin3e716_iter lin3e768_choose lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry
 lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten
 lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot lin3w37_chain.
Local Notation F1 := lin3f27_link.F1.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation childSiteX := lin3w37_stop.childSiteX.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP secondOut.
Definition yhiO n z ex : nat := let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in let D:=dP (lin3e584_row.profile k (S z)) in hi3+lin3xy6_olds.olds k z+6+3*D+Pnx D+13+ex.
Lemma cap_room n z ex : let k:=level n in let D:=dP (lin3e584_row.profile k (S z)) in let Ct:=Pnx D in k=z+7 -> 16*ex<=D+4000 ->
 yhiO n z ex+2*Ct+4<=lin3e714_train.limit (S Ct).
Proof.
 intros k D Ct K Ex. pose proof (lin3xy6_olds.old_limit n z K) as RL. cbv zeta in RL. fold k in RL.
 unfold Ct,D in *. unfold yhiO. cbv zeta. fold k. set (T:=dP (lin3e584_row.profile k (S z))) in *.
 assert (P3D:Pnx (lin3e38_lvl.PL k 3)<=T).
 { unfold T. rewrite lin3e684_depth.price_at. change (Pnx (lin3e38_lvl.PL k 3)) with (lin3e38_lvl.PL k 4). replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply lin3v22_rows.le_liftP. }
 assert (L2:lin3e714_train.limit (lin3e38_lvl.PL k 3)+16*T<=lin3e714_train.limit (S (Pnx T))).
 { unfold lin3e714_train.limit. rewrite !Nat.pow_2_r. unfold Pnx in *. clear -P3D. nia. }
 assert (T128:128<=T) by (destruct (lin3f59_rows.origin_basic k z ltac:(clear - K k;lia) ltac:(clear - K k;lia)) as (_ & _ & L & _);exact L).
 unfold Pnx in *. clear -RL L2 Ex T128. lia.
Qed.
(* what the end's own rows (rearRows) are short of the walked ones goes to rc *)
Definition rcX k z rc ex : nat := rc+(lin3xy6_olds.olds k z+ex-rowsGrow (rearRows k z)).
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3v23_chain.low10R lowa lowb).
Local Notation endSizeR := (lin3v23_chain.endSizeR lowa lowb).
Definition RowsB (sl ex:nat) n z hh cb mg3 fr3 mgo gB (B:list run->list run) : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (lin3e584_row.profile k (S z)) in
 sl<=hi3 /\ (rOK mg3 -> rOK mgo) /\
 lin3xy6_walk.link mg3 mgo (Pnx P2) D fr3 F1 (low10R n hh cb) (hi3-sl) gB B /\ gB<=lin3xy6_olds.olds k z+sl+ex /\
 forall w,tenFull k z w ->
  tenShape w /\ exists bd,lin3f31_ten.tenGuard1 mgo D F1 w (low10R n hh cb) (hi3-sl+gB) F1 bd (yhiO n z ex).
Theorem front_B sl n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb mgo Do gB B Rf :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 lin3ya4_car0.HeadS lowa lowb sl n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (B Rf) 0inf ->
 lin3xy6_walk.link mg3 mgo (Pnx P2) Do fr3 fo (low10R n hh cb) (hi3-sl) gB B -> (rOK mg3 -> rOK mgo) ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len e y,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den Rf 0inf) /\
  rOK mgo /\
  frontAt mgo (Do) fo y e /\
  low10R n hh cb<=y<=hi3-sl+gB /\ y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+gB.
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO RK Td L6.
 destruct (Head U h a t g R Fb Td L6) as (e1 & y1 & o1 & l1 & Run1 & R3 & M1 & Y1 & Yu1 & I1).
 fold m' k q C P P2 m x T hi hi3 in Run1,M1,Y1,Yu1,I1.
 destruct (RO y1 e1 Y1 M1) as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
 exists (fun z:side=>o1 (o2 z)),(l1+l2),e2,y2.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[rewrite <-(D2 Rf),<-EU;exact I1|].
 split;[exact (RK R3)|]. split;[exact M2|]. split;[clear -Y1 W2;lia|clear -Yu1 W2;lia].
Qed.
Theorem blank_B sl n (TD:tailRel) hh rc cb mg3 fr3 fo U h a t g R Fb mgo gB B D w Tf fr10 bd yhi kind N :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 lin3ya4_car0.HeadS lowa lowb sl n TD hh rc cb mg3 fr3 ->
 den U 0inf=den (B (runsZ D w Tf)) 0inf ->
 lin3xy6_walk.link mg3 mgo (Pnx P2) D fr3 fo (low10R n hh cb) (hi3-sl) gB B -> (rOK mg3 -> rOK mgo) ->

 tenGuard1 mgo D fo w (low10R n hh cb) (hi3-sl+gB) fr10 bd yhi ->
 suffix kind N=den Tf 0inf ->
 looseK (fK fr10)=lin3e93_sweep.KE -> farOKd kind (looseK (fK fr10)) ->
 128<=N -> N+2<=PEof (Pnx D) -> yhi+N+5<=limit N ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists obj len st r X kd hd y b,
  StepOKC (scE m' Fb) obj len st /\
  obj 0inf=incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf /\
  rOK r /\ (0<=X)%Z /\ margin r X kd hd y b st /\ low10R n hh cb+tenLow D w+Pnx D+N+6<=y /\
  y+sl<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+gB+(tenLen w+3*D+Pnx D+12)+N+8 /\ lin3f83_kind.endKind kind 0 kd hd /\
  (forall W G,lin3e93_sweep.Rep (scE m' Fb) W G -> (Z.of_nat len<=p4 (y+7)+6*p4 (PEof (Pnx D)))%Z).
Proof.
 intros m' k q C P P2 m x T hi hi3 Head EU RO RK TG Tail HK OK N128 NP Lim Td L6.
 destruct (front_B sl n TD hh rc cb mg3 fr3 fo U h a t g R Fb mgo D gB B (runsZ D w Tf) Head EU RO RK Td L6)
   as (o1 & l1 & e & y & Run1 & I1 & R0 & M & Y10 & Yu10).
 fold m' k q C P P2 m x T hi hi3 in Run1,I1,R0,M,Y10,Yu10.
 assert (L64:64<=low10R n hh cb).
 { destruct TG as (?&?&?&?&?&_&_&_&_&H&_). exact H. }
 destruct (lin3f80_f74_low.ten_link2 _ D _ w (low10R n hh cb) (hi3-sl+gB) fr10 bd yhi y e TG Y10 M)
   as (o2 & l2 & e2 & mg' & y2 & Run2 & Rm & M2 & Y2 & Yh2 & D2).
 rewrite HK in M2,OK.
 destruct (lin3f84_kind.far_end_d4 mg' (PEof (Pnx D)) kind 0 y2 bd N e2 Tf Rm N128 NP ltac:(lia) ltac:(lia)
   (Nat.le_0_l 1) OK Tail M2)
   as (o3 & l3 & st & r' & X' & k' & h' & q' & b' & Run3 & E & Rr & Xp & M3 & Sz & EK & L3).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2) as Run12.
 exists (fun z:side=>o1 (o2 (o3 z))),(l1+l2+l3),st,r',X'. exists k',h',q',b'.
 split;[exact (StepOKC_trans _ _ _ _ _ _ _ (lin3f79_base.StepOKL_weak _ _ _ _ Run12) Run3)|].
 split;[rewrite E,<-D2;symmetry;exact I1|].
 split;[exact Rr|]. split;[exact Xp|]. split;[exact M3|]. split;[clear -Y10 Yu10 Y2 Sz;lia|].
 split;[clear -Y10 Yu10 Y2 Sz;lia|]. split;[exact EK|].
 intros W G HR.
 pose proof (lin3f81_top.len_between _ _ _ W G _ _ _ _ _ _ HR (lin3f79_base.StepOKL_law _ _ _ _ W G Run12 HR) Rm (Z.lt_le_incl _ _ (p4_pos _)) M2) as LB.
 pose proof (lin3f81_top.p4_mono (y2+9) (q'+7) ltac:(clear -Sz;lia)) as PM.
 clear -LB PM L3. lia.
Qed.
Theorem end_B sl n (TD:tailRel) hh rc cb mg3 fr3 ex mgo gB B (t:bool) u r z res w R U (mid:Q*tape) :
 let k:=level n in let q:=lastTurn k in let Ct:=Pnx (dP (lin3e584_row.profile k (S z))) in
 7<=k -> k mod 4=0 ->
 lin3ya4_car0.HeadS lowa lowb sl n TD hh rc cb mg3 fr3 ->
 RowsB sl ex n z hh cb mg3 fr3 mgo gB B ->
 yhiO n z ex+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 stableTail t u r k z R -> tenFull k z w -> U=B (runsZ (dP (lin3e584_row.profile k (S z))) w R) ->
 c0 -[tm]->+ mid -> lin3w37_stop.childSiteX n TD U mid ->
 (forall kd hd y len,endSizeR n hh (rcX (level n) z rc ex) cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len -> 3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 exists dst,mid -[tm]->+ dst /\ c0 -[tm]->+ dst /\
  endStateM (S n) (fun kd hd y len=>endSizeR n hh (rcX (level n) z rc ex) cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len) res dst.
Proof.
 intros k q Ct K7 K4 Head (Sl & RK & RO & GR & TF) Lim Stb Ex EU Reach End Lo.
 destruct (TF w Ex) as (TSh & bd & TG).
 destruct (tail_in_set _ _ _ _ _ _ Stb) as (kind & N & TSet & Sf).
 pose proof (tail_bound _ _ _ _ _ _ _ TSet) as [B1 B2]. fold k Ct in B1,B2.
 pose proof (far_kinds_d t u r k z kind N TSet) as OK.
 destruct End as (h' & a & t' & g' & R' & Td & L6 & At).
 assert (D128:128<=dP (profile k (S z))) by (destruct TG as (?&?&?&?&?&_&_&_&H&_);exact H).
 pose proof (limit_mono (S Ct) N ltac:(lia)) as LM.
 assert (EU2:den U 0inf=den (B (runsZ (dP (profile k (S z))) w R)) 0inf) by (rewrite EU;reflexivity).
 destruct (blank_B sl n TD hh rc cb mg3 fr3 F1 U h' a t' g' R' (lin3e91_chain.Fb1R (S n)) mgo gB B _ w R F1 bd (yhiO n z ex) kind N
   Head EU2 RO RK TG Sf eq_refl OK ltac:(unfold Ct,Pnx in B1;(clear - B1 D128 k;lia)) ltac:(fold k Ct;unfold PEof;(clear - B2 Ct;lia)) ltac:(clear - B2 Ct LM Lim;lia) Td L6)
   as (obj & len & st & r' & X' & kd & hd & y & b & HS & E0 & Hr & HX & HM & Sz & Su & EK & LB).
 assert (Hy:endSizeR n hh (rcX (level n) z rc ex) cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len).
 { destruct TSh as (gs0 & yy & gg & rest & Ew & Lg). rewrite Ew in Sz,Su. cbn [tenLow tenLen] in Sz,Su.
   rewrite Lg in Su.
   pose proof At as At2. destruct At2 as (s' & np & _ & _ & _ & _ & HRp & _).
   split;[exists kind,N;split;[exact TSet|];split;[exact EK|];split;[exact Sz|fold k in Su,GR;unfold rcX;cbv zeta;fold k;clear -Su GR;lia]|exact (LB _ _ HRp)]. }
 destruct (four_single n K4) as (E4 & _).
 destruct (Lo kd hd y len Hy) as [Lo1 Lo2].
 destruct (margin_pays (S n) (lin3e91_chain.Fb1R (S n)) _ _ _ mid len st r' X' kd hd y b res E4 At Hr HX HM Lo1 Lo2)
   as (HE & Hc & Hg).
 destruct (child_gap0 (S n) (lin3e91_chain.Fb1R (S n)) _ _ _ mid obj len st E4 At HS E0 HE Hc) as (dst & Run & gd & Eg & ->).
 eexists. split;[exact Run|]. split;[exact (progress_trans _ _ _ _ Reach Run)|].
 exists (Z.to_nat (lin3f07_class.ggR (S n) (lin3e91_chain.Fb1R (S n)) len st-lin3e121_ind.costL (S n) (lin3e91_chain.Fb1R (S n)))),gd,len,st,r',X'.
 exists kd,hd,y,b.
 split;[exact Eg|]. split;[unfold lin3e202_path.at_B;rewrite <-next_front;reflexivity|].
 split;[exact (lin3f07_parent.Fin_endTail st)|]. split;[unfold lin3e218_space.ample;(clear - Hg;lia)|].
 split;[reflexivity|]. split;[exact Hr|]. split;[exact HX|]. split;[exact HM|exact Hy].
Qed.
End Low.
(* from beforeTwo over the rows the entry gives to the child's site over the rows the child walks *)
Definition CrossB n (TD:tailRel) (B0 B:list run->list run) : Prop := forall X c,lin3e729_inner.beforeTwo n (B0 X) c -> exists dst,c -[tm]->+ dst /\ childSiteX n TD (B X) dst.
Theorem step_B la lb sl ex n0 z (TD:tailRel) hh rc cb mg3 fr3 mgo gB B0 B (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 -> CrossB n TD B0 B ->
 forall e,ex<=e -> lin3xu0_level.cost k 2 true<=e -> 16*e<=dP (lin3e584_row.profile k (S z))+4000 -> lin3ya4_car0.HeadS la lb sl n TD hh rc cb mg3 fr3 -> RowsB la lb sl ex n z hh cb mg3 fr3 mgo gB B -> lin3xv4_entry.PassL n0 z B0 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3v23_chain.childOutR la lb n z hh (rcX (level n) z rc ex) cb (lin3v19_floor.resOf n) dst /\ lin3v23_low.handOKR la lb n z hh (rcX (level n) z rc ex) cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh Site e Xe Ce Ee Head Rows Ps Start Nx. assert (K7:7<=k) by lia.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 assert (Ex:16*ex<=dP (lin3e584_row.profile k (S z))+4000) by (clear -Xe Ee;lia).
 assert (Rx:rowsGrow (rearRows k z)+rcX k z rc ex<=lin3xy6_olds.olds k z+6*P+18+e) by (pose proof (lin3xy6_olds.rear_le n z Ek) as RL;fold k in RL;unfold rcX;clear -RL Rc Xe Ce;lia).
 destruct (lin3v23_size.child_floor_stepR la lb n z hh (rcX (level n) z rc ex) cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (cap_room n z ex Ek Ex) as Lim.
 destruct (lin3xv4_entry.two_top n0 z Ek (Nat.lt_le_incl _ _ Z1) B0 src Ps (lin3v05_end.entW_next _ _ _ Nx)) as (mid & t & u & r & w & R & R1 & Bt & Full & Stb & WI).
 destruct (Site _ mid Bt) as (dst0 & R2 & End).
 destruct (end_B la lb sl n TD hh rc cb mg3 fr3 ex mgo gB B t u r z (lin3v19_floor.resOf n) w R _ dst0 K7 K4 Head Rows Lim Stb
  Full eq_refl (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ R1 R2)) End (fun kd hd y len H=>Lo t u r kd hd y len WI H)) as (dst & R3 & _ & Fin).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 (progress_trans _ _ _ _ R2 R3))|]. split.
 - refine (lin3i30_top.end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2). eexists t,u,_. exact (conj WI (conj H1 H2)).
 - split;[exact Band|]. split.
   + exact (lin3xy6_size.facts_more la lb n z hh (rcX (level n) z rc ex) cb e Ek Ev Hh C0 Rx Ee).
   + intros kd hd y len H. exact (lin3xy6_size.win_more la lb n z hh (rcX (level n) z rc ex) cb e kd hd y len Ek Ev Hh C0 Rx Ee H).
Qed.
End lin3xy6_step.

Module lin3xy6_prod.
(* The child step from row states: the premises. Step is the statement of the child's step; HeadAt is root, stop and row two as one argument (the
   crossing and the child's head). *)
Import Individual62 lin3r_rules lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xv4_state
 lin3ya6_lcover lin3xx7_state lin3e223_place lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail
 lin3e725_tag lin3f27_fold lin3f27_link lin3f34_entry lin3f34_rows lin3f49_tail lin3f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train
 lin3e735_read lin3e640_stop lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3f10_guard.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Section Prod.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation P := (upperP k).
Definition Step : Prop := forall src:Q*tape,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3xs4_kid.lineStep n z src.
Definition HeadAt : Prop := exists la lb hh cb TD rc mg fr,(22<=mg<=23)%Z /\ lin3xs4_kid.sizes n hh cb /\ rc<=6*P+18 /\ lin3ya4_gen.SiteG n TD /\ lin3w37_chain.childHeadX la lb n TD hh rc cb mg fr.
End Prod.
End lin3xy6_prod.
