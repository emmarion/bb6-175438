(* lin3xs6_z_ex6u_c_x06_w_i32_exit: lin3ex6u_c_x06_w_i32_exit WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex6u_c_x06_w_i32_exit. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e226_space lin3e227_relay lin3e233_mark lin3e233_train lin3e242_fall lin3e242_limit lin3e249_guard lin3e279_rows lin3e281_clear lin3e288_class lin3e306_contact lin3e306_descend lin3e306_gap lin3e34_tr lin3e35_kap lin3e368_origin lin3e371_end lin3e41_tow lin3e42_fast lin3e508_dist lin3e512_turn lin3e520_gaps lin3e521_scale lin3e525_tick lin3e532_budget lin3e536_flow lin3e537_cross lin3e551_read lin3e552_scan lin3e558_quiet lin3e560_bank lin3e560_gap lin3e564_small lin3e565_seed lin3e570_lift lin3e570_quiet lin3e570_ready lin3e570_row lin3e570_slots lin3e572_short lin3e572_start lin3e582_path lin3e583_four lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep lin3ex6u_c_h53_stack lin3ex6u_c_i27_grow lin3ex6u_c_i32_exit lin3ex6u_c_x03_u_i32_root lin3ex6u_c_x06_base lin3ex6u_c_x06_w_h52_chain lin3ex6u_c_x06_w_h52_tower lin3ex6u_c_x06_w_i27_grow lin3ex6u_c_x06_w_i27_life lin3f07_parent lin3f83_class lin3h12_join lin3h12_route lin3h14_open lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h30_ladder lin3h50_lift lin3h52_chain lin3h53_stack lin3h56_stack lin3h61_kind lin3h62_rows lin3h67_far lin3i25_band lin3i25_sizes lin3i27_grow lin3i32_exit lin3i32_fail lin3xs6_z_i32_fail lin3i32_tok lin3r_rules lin3x03_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e227_relay lin3h12_route lin3e560_gap lin3e582_path lin3e512_turn lin3h15_e505_step lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3h12_join lin3e288_class lin3e42_fast lin3h30_ladder lin3e537_cross lin3e508_dist lin3e20_zone lin3e223_place lin3e34_tr lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e213_train.
From L3 Require Import lin3e42_fast.
From L3 Require Import lin3e583_four lin3e570_row lin3e570_slots lin3e570_lift lin3e570_ready lin3e565_seed lin3e551_read lin3e558_quiet lin3h50_lift.
From L3 Require Import lin3h53_stack lin3h56_stack lin3i25_sizes lin3i25_band.
From L3 Require Import lin3i27_grow lin3e570_quiet lin3e564_small lin3e572_short lin3e572_start lin3e560_bank lin3e551_read lin3e558_quiet lin3e552_scan lin3e288_class lin3i32_tok.
From L3 Require Import lin3i32_fail lin3xs6_z_i32_fail.
From L3 Require Import lin3i32_exit.
From L3 Require Import lin3ex6u_c_x06_w_i32_exit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Local Open Scope nat_scope.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales5 := lin3e249_guard.scales5.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Open Scope nat_scope.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Opaque lin3h22_values.amountAt.
Local Notation matureLine := lin3x03_pay.anyLevel.
Section Fail.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrFailed := (lin3i32_exit.irrFailed n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_fail FbN m g (mid:Q*tape) v r0 X kd hd bb st :
 let E:=farE e C (S (S m)) in let f:=farX e C (S (S m)) in
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^m-3+4^m) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> S m+5<=5*P0K ka ->
 scales5 f v -> (38*p4 E<=Z.of_nat g)%Z -> (Z.of_nat g<p4 (f-3))%Z ->
 lin3xs6_z_e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrTouched n d2 dsc FbN (lin3f07_parent.endTail st) m g mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN m kd (2+v+f) dst.
Proof.
 intros E f L T HJ K5 Res Top Mg Kn (z & y1 & tok & Far & O & St & Pr & Pres & Rd).
 pose proof (pow4_pos m) as Pm.
 pose proof (level_rows n (S m) HJ) as (Sp & _ & Sc).
 pose proof T as T'. destruct T as (T & LA & IB).
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 assert (K6:6<=ka) by lia.
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 pose proof (far_touch e C (S m) p Ep) as EF. pose proof (far_life e C (S m) p Ep) as EL.
 fold E in EF,Sc. fold f in EL.
 change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in Sc. rewrite <-EP in EF,EL,Sp,Sc.
 set (dn:=dsc m) in *. set (rn:=bT m) in *. set (P:=dP dn) in *.
 assert (EH:dbHeight P p=E-1).
 { rewrite <-EF. unfold dbHeight,lin3e371_end.endHeight,lin3e242_limit.finalSize. lia. }
 assert (E2:E=S (S (E-2))) by (rewrite <-EF;unfold lin3e242_limit.finalSize;lia).
 assert (Ef:f=3+z3 (S (Pnx P)) (E-2)).
 { rewrite <-EL,<-EF. unfold lin3e242_limit.finalSize. f_equal. }
 fold E in Far,Pr. rewrite <-EH in Pr.
 assert (U5:5<=P) by (pose proof (proj1 (proj1 RA));lia).
 destruct IB as (F & Lr & B).
 destruct (row_three dn rn 1 (N.of_nat (tok-2)) (fresh tok) true E
    (fun u V=>F u ltac:(lia)) Pres eq_refl) as (s & Wa & J & Tl & D).
 rewrite (row_slots dn rn 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z9. rewrite Tl in Z9.
 set (s0:=(rowList dn rn 4,sixGap P,Some (feeAt dn rn 1),Some (savedAt dn rn 1 (N.of_nat (tok-2))))) in *.
 assert (Z0:s=[lvOf P s0]) by exact Z9. clear Z9.
 assert (C1:(4100<=feeAt dn rn 1)%N).
 { pose proof (proj2 J) as Ob. rewrite Z0 in Ob. apply read_stock in Ob. exact (proj2 Ob). }
 pose proof (row_slots_paid dn rn 4 (F 4 ltac:(lia))) as Qs.
 pose proof (proj1 (proj2 (proj1 (proj1 Qs)))) as M.
 pose proof (price_cap dn rn 1 (F 1 ltac:(lia))) as Kc.
 pose proof (low_contact P p tok (rowPrice dn rn 1) (rowPrice dn rn 2) RA Sp Pr
    ltac:(unfold P;lia) (price_cap dn rn 2 (F 2 ltac:(lia)))) as Xc.
 pose proof (tok_top dn (rowIn dn rn 4) (rowList dn rn 4) (rowPrice dn rn 4)
    (feeAt dn rn 1) (savedAt dn rn 1 (N.of_nat (tok-2))) U5 Qs (proj1 (price_position dn rn 4 M))
    C1 Lr B Xc) as V0.
 fold P in V0. fold s0 in V0.
 pose proof (proj2 (rows_still _ _ _ _ _ _ _ _ _ g Wa)) as A3.
 pose proof (tower_linked n d2 dsc m T' m 0 ltac:(lia)) as Lk9. fold dn rn P in Lk9.
 pose proof (tower_bottom n d2 dsc m T' EP2) as Bot. fold dn P in Bot.
 pose proof (tower_clock n d2 dsc m T') as Clk. fold dn rn in Clk.
 set (l0:=rU 0 m) in *.
 assert (Cn:forall q, cnt l0 q=4^m*q) by (intro q;unfold l0;apply rows_cnt).
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 remember (4^m) as q4 eqn:Eq4.
 set (ht:=3*q4-3+q4) in *.
 assert (Lk3:linked (moved l0 1) P (rowIn dn rn) 1 3).
 { apply (linked_moved l0 P (rowIn dn rn) 0 1 3). apply linkedC_linked.
   exact (linkedC_less dsc _ _ _ _ 9 4 ltac:(lia) Lk9). }
 assert (Bot3:botP (moved l0 1) P=Pnx (dP d2)) by (rewrite botP_moved;exact Bot).
 pose proof (botU_moved l0 0 1) as BU1. change (0+1) with 1 in BU1.
 assert (Ein3:forall i, i<cnt (moved l0 1) 3 ->
   botF (moved l0 1) (rowIn dn rn) (botU (moved l0 1) 1+i)=childClock d2 (amK ka) (ht+i)).
 { intros i Hi. rewrite cnt_moved,Cn in Hi. rewrite botF_moved,BU1,Cn.
   replace (botU l0 0+q4*1+i) with (botU l0 0+(q4+i)) by lia. rewrite Clk by lia. f_equal. unfold ht. lia. }
 assert (L3:lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K ht (cnt (moved l0 1) 3)).
 { rewrite cnt_moved,Cn. split;[exact K7|]. split;[intros Q0 HQ;apply Room;lia|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia|].
   split;[exact EP2|]. split;[exact R|]. lia. }
 destruct (lin3ex6u_c_x06_w_i27_life.irr_stackD n d2 W U K FbN _ (moved l0 1) P (rowIn dn rn) 1 ht 3 z y1 (fresh tok) true E g true E g s mid
   L3 Rd O St Lk3 Bot3 Ein3 A3 Res Far) as (w & y2 & c1 & Run1 & Far1 & O1 & St1 & Rd1 & _ & _).
 rewrite cnt_moved,Cn in Far1,O1,Rd1. rewrite moved_moved in St1. change (1+3) with 4 in St1.
 set (h3:=ht+q4*3) in *.
 assert (ED3:2*S (thirdDate ht)+2+8*(q4*3)=2*S (thirdDate h3)+2) by (unfold h3,thirdDate;lia).
 rewrite ED3 in Far1,Rd1.
 assert (Lk1:linked (moved l0 4) P (rowIn dn rn) 4 1).
 { apply (linked_moved l0 P (rowIn dn rn) 0 4 1). apply linkedC_linked.
   exact (linkedC_less dsc _ _ _ _ 9 5 ltac:(lia) Lk9). }
 rewrite Z0 in St1.
 destruct (tok_stack (moved l0 4) true E g P (rowIn dn rn) 4 (S (Pnx P)) y2 [lvOf P s0] _ Lk1 St1 V0)
   as (s1 & wf1 & A4 & V4 & St4).
 pose proof (botU_moved l0 0 4) as BU4. change (0+4) with 4 in BU4.
 rewrite botP_moved,Bot,botF_moved,BU4,cnt_moved,!Cn in A4,V4.
 set (c1n:=q4*1-1) in *. assert (Ec:q4=S c1n) by (unfold c1n;lia). clearbody c1n.
 assert (Ein4:forall i, i<=c1n -> botF l0 (rowIn dn rn) (botU l0 0+q4*4+i)=childClock d2 (amK ka) (h3+i)).
 { intros i Hi. replace (botU l0 0+q4*4+i) with (botU l0 0+(q4*4+i)) by lia. rewrite Clk by lia.
   f_equal. unfold h3,ht. lia. }
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) c1n _ h3 _ _ _ _ _ _ _ _
   (fun i Hi=>Ein4 i ltac:(lia)) A4) as A4'.
 rewrite (Ein4 c1n (le_n _)) in V4.
 destruct (lin3ex6u_c_x06_w_h52_tower.tower_runG n FbN _ d2 W U K h3 c1n w y2 true E g true E g s1 c1 K7
   ltac:(intros _;apply Room;unfold thirdDate,h3,ht;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate,h3,ht;lia)
   Rd1 EP2 R ltac:(unfold h3,ht;lia) ltac:(unfold h3,ht;lia) O1 A4' Res Far1)
   as (w2 & c2 & Run2 & Far2 & O2 & Rd2 & _ & _).
 set (h4:=h3+c1n) in *.
 assert (ED4:2*S (thirdDate h3)+2+8*c1n=2*S (thirdDate h4)+2) by (unfold h4,thirdDate;lia).
 rewrite ED4 in Far2,Rd2.
 destruct (tok_one d2 (amK ka) h4 w2 s1 (S (Pnx P)) wf1 true E g RA2
   (lin3ex6u_c_h53_stack.rect_paidN d2 W (amF ka) U K (S h4) R ltac:(unfold h4,h3,ht;lia) ltac:(unfold h4,h3,ht;lia))
   O2 V4) as (s2 & wf2 & A5 & V5 & O5).
 rewrite EP2 in A5,V5.
 set (D4:=2*S (thirdDate h4)+2) in *.
 assert (Eamt:forall i, i<=3 -> rowIn d2 (amK ka) (thirdDate h4+i)=@lin3h52_chain.amtD true ka (D4+2*i)).
 { intros i Hi. rewrite (lin3ex6u_c_i32_exit.two_amount ka d2 W U K (thirdDate h4+i) R ltac:(unfold thirdDate,h4,h3,ht;lia)).
   f_equal. unfold D4,thirdDate. lia. }
 destruct (lin3ex6u_c_x06_w_h52_chain.root_runG n FbN _ 3 (rowIn d2 (amK ka)) (thirdDate h4) D4 true E g w2 true E g s2 c2
   K7 ltac:(intros _;apply Room;unfold D4,thirdDate,h4,h3,ht;lia) ltac:(unfold D4;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D4,thirdDate,h4,h3,ht;lia)
   Rd2 (fun i Hi=>Eamt i ltac:(lia)) A5 Res Far2) as (c3 & Run3 & Far3 & Rd3 & _ & _).
 set (D5:=D4+2*3) in *.
 rewrite (Eamt 3 (le_n _)) in V5. fold D5 in V5. rewrite (@lin3h52_chain.amtD_eq true) in V5.
 destruct (@lin3ex6u_c_x03_u_i32_root.tok_root true ka D5 _ (S (Pnx P)) s2 wf2 ltac:(lia) (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia))
   ltac:(exact I)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D5,D4,thirdDate,h4,h3,ht;lia)
   Rd3 V5) as (V6 & Bl & Rd6).
 destruct V6 as (d & ds & row & ss & Ed & Sh & Ej & Ez & Ew).
 rewrite (@lin3h52_chain.rowD_eq true) in Far3. rewrite Ez in Far3.
 rewrite (lin3h52_chain.due_lineT ka) in Sh,Ew.
 set (Q5:=2*D5+3) in *.
 assert (Sh':shortPath d ds row ss (balanceAt ka (17+8*Q5) (2+2*Q5))) by exact Sh.
 assert (Ew':forall a, zoneT (d::ds) (cleared (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)) a) []=
   @lin3h15_e505_step.line true ka (2*(D5+2)) (startRow (D5+2) (@lin3h17_e512_turn.refund true ka D5)) (wf2 a))
   by (intro a;symmetry;exact (Ew a)).
 pose proof (fail_shortK n FbN Q5 d ds row ss c3 (E-2) g v r0 X kd hd bb st) as FS.
 cbv zeta in FS. rewrite Ej in FS. rewrite <-Ef in FS. rewrite <-E2 in FS.
 assert (Band:(2*p4 (E-2)<=Z.of_nat g /\ Z.of_nat g<p4 (z3 (S (Pnx P)) (E-2)))%Z).
 { split.
   - pose proof (lin3h12_route.four_le (E-2) E ltac:(lia)). pose proof (lin3e508_dist.quad_pos E). lia.
   - replace (z3 (S (Pnx P)) (E-2)) with (f-3) by (rewrite Ef;lia). exact Top. }
 destruct (FS ltac:(lia) Ed Sc K5 Band ltac:(intros _;unfold Q5;lia)
   ltac:(apply Room;unfold Q5,D5,D4,thirdDate,h4,h3,ht;lia) Sh' Mg Kn Far3)
   as (sk & pk & tt & a & c4 & A2 & Bt & Run4 & FK & KC).
 rewrite (Ew' a) in FK. replace (S Q5) with (2*(D5+2)) in FK by (unfold Q5;lia).
 pose proof (Bl a true 0 0) as B3.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) B3)) as B3'.
 destruct (lin3h61_kind.near_kind n FbN sk pk (2*(D5+2)) 3 true 0 _ true _ c4
   ltac:(change (lin3e368_origin.origin true) with 1;lia)
   ltac:(apply Room;unfold D5,D4,thirdDate,h4,h3,ht;lia) B3' FK) as (c5 & Run5 & FK5).
 exists c5. split.
 { apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 (evstep_trans _ _ _ _ Run2 Run3))).
   exact (progress_evstep_trans _ _ _ _ Run4 Run5). }
 assert (EDf:2*S (thirdDate (8*q4-3))+2=D5+2) by (unfold D5,D4,thirdDate,h4,h3,ht;lia).
 assert (Ehf:8*q4-3=S h4) by (unfold h4,h3,ht;lia).
 set (wt:=[lvOf P (empty_row dn (rowIn dn rn 4) s0 a)]).
 exists sk,pk,tt,a. exists (wf2 a). exists (wf1 a). exists wt. cbv zeta. rewrite <-Eq4. rewrite EDf.
 split.
 { unfold lin3h52_chain.rowD. replace (D5+2-2) with D5 by lia.
   replace (2*(D5+2)+3) with (2*D5+7) in FK5 by lia. replace (2*(D5+2)+3) with (2*D5+7) by lia. exact FK5. }
 split;[exact KC|]. split;[exact A2|]. split;[exact Bt|].
 split;[rewrite Ehf;exact (O5 a)|].
 split.
 { pose proof (St4 a) as S5. rewrite moved_moved in S5. exact S5. }
 split.
 - assert (O2':observed P (rowIn dn rn 4) s wt).
   { rewrite Z0. eapply keeping;[reflexivity|exact (proj1 Qs)]. }
   assert (Tt:v+f<=tt).
   { destruct KC as [(_ & _ & H1 & H2)|[(_ & _ & H1 & H2)|(_ & _ & H1 & H2)]];lia. }
   assert (Hs:stocked P (dM dn) wt).
   { pose proof (fresh_stock P (dM dn) (N.to_nat a) (tt-1) RA (max_width dn (proj1 (proj1 LA)))
       ltac:(rewrite Ef in Tt;unfold z3,Pnx in Tt;lia)
       ltac:(replace (S (tt-1)) with tt by (rewrite Ef in Tt;unfold z3 in Tt;lia);lia)) as FS2.
     unfold stocked,wt,empty_row. rewrite visible_row.
     change (B0of P (dM dn)<=Z.of_N (a-2))%Z.
     change (B0of P (dM dn)<=Z.of_N (N.of_nat (N.to_nat a-2)))%Z in FS2. lia. }
   pose proof (hold_row dn rn 4 s wt (proj1 (proj2 (proj1 (proj1 LA)))) J O2' Hs) as P5.
   split;[exact P5|]. split;[|reflexivity].
   apply (row_clock _ _ _ _ _ P5). eexists. unfold wt,empty_row. rewrite visible_row. reflexivity.
 - replace (D5+2-2) with D5 by lia. exact Rd6.
Qed.
Theorem irr_fail_credit FbN m res fc g (mid:Q*tape) v r0 X kd hd bb st :
 let E:=farE e C (S (S m)) in let f:=farX e C (S (S m)) in
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^m-3+4^m) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> S m+5<=5*P0K ka ->
 scales5 f v -> creditAt res e fc -> E+3<=res ->
 (Z.of_nat fc-32*p4 E<=Z.of_nat g)%Z -> g<=fc -> (Z.of_nat fc<p4 (f-3))%Z ->
 lin3xs6_z_e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrTouched n d2 dsc FbN (lin3f07_parent.endTail st) m g mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN m kd (2+v+f) dst.
Proof.
 intros E f L T HJ K5 Cr Band Lo Hi Top Mg Kn G.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 assert (EL0:e+9<=E).
 { unfold E. rewrite (farE_step e C (S m) ltac:(lia)). pose proof (farE_low e C (S m)). lia. }
 pose proof (lin3h12_join.credit_reserve res e (S E) fc ltac:(lia) ltac:(lia) Cr) as Rv.
 rewrite fourS in Rv. pose proof (lin3e508_dist.quad_pos E) as PE. unfold E,f in *.
 exact (irr_fail FbN m g mid v r0 X kd hd bb st L T HJ K5 ltac:(lia) ltac:(lia) Mg Kn G).
Qed.
Theorem irr_to_fail FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=ka-6 in let f:=farX e C (ka-4) in
 m0<=M ->
 (forall j, m0<=j<M -> lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ lin3ex6u_c_i27_grow.towerOK n d2 dsc j) ->
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^M-3) (5*4^M) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc M -> ka<=5*P0K ka ->
 creditAt res e fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> scales5 f v ->
 lin3xs6_z_e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 irrGrown n d2 dsc FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN M kd (2+v+f) dst.
Proof.
 intros M f HM H LM TM HP Cr Band Top K5 Mg Kn GO G.
 destruct LM as (K7 & Room & Lim & EP2 & R & HU & HK).
 assert (K6:6<=ka) by lia. pose proof (pow4_pos M) as Pm.
 assert (EM:ka-4=S (S M)) by (unfold M;lia).
 assert (L1:lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^M-3) (4^M)).
 { split;[exact K7|]. split;[intros Q0 HQ;apply Room;lia|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia|].
   split;[exact EP2|]. split;[exact R|]. lia. }
 assert (L2:lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^M-3+4^M) (4*4^M)).
 { split;[exact K7|]. split;[intros Q0 HQ;apply Room;unfold thirdDate in *;lia|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia|].
   split;[exact EP2|]. split;[exact R|]. lia. }
 destruct (lin3ex6u_c_x06_w_i27_grow.irr_growth n d2 W U K dsc FbN _ res fc m0 y mid HM H L1 TM HP Cr Band GO G)
   as (g & c1 & Run1 & G1 & Lo & Hi).
 unfold irrBand in Band. unfold f in *. rewrite EM in Band,Lo,Top,K5 |- *.
 destruct (irr_fail_credit FbN M res fc g c1 v r0 X kd hd bb st L2 TM ltac:(unfold M;lia) K5 Cr Band Lo Hi Top
   Mg Kn G1) as (dst & Run2 & F2).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|exact F2].
Qed.
End Fail.
