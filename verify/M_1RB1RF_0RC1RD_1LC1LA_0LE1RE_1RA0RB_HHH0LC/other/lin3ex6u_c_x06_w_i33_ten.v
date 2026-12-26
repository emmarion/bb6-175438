From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e221_loop lin3e223_place lin3e226_space lin3e227_relay lin3e227_upper lin3e233_mark lin3e233_train lin3e242_fall lin3e249_guard lin3e261_birth lin3e279_rows lin3e281_clear lin3e297_threshold lin3e299_loose lin3e306_contact lin3e306_descend lin3e306_gap lin3e368_origin lin3e38_sz lin3e41_tow lin3e42_fast lin3e512_turn lin3e520_gaps lin3e521_scale lin3e525_tick lin3e532_budget lin3e536_flow lin3e537_cross lin3e560_gap lin3e565_seed lin3e570_block lin3e570_chain lin3e570_lift lin3e570_ready lin3e570_row lin3e570_slots lin3e572_start lin3e582_path lin3e583_block lin3e583_four lin3e614_seed lin3e619_place lin3e626_direct lin3e626_kind lin3e626_leaf lin3e640_stop lin3e93_sweep lin3ex6u_c_h53_stack lin3ex6u_c_i27_grow lin3ex6u_c_i32_exit lin3ex6u_c_i33_row lin3ex6u_c_i33_ten lin3ex6u_c_x03_u_i32_root lin3ex6u_c_x06_base lin3ex6u_c_x06_w_i27_life lin3ex6u_c_x06_w_i32_kind lin3h12_route lin3h14_open lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h28_place lin3h30_ladder lin3h52_chain lin3h53_stack lin3h56_stack lin3h61_kind lin3h62_rows lin3h67_far lin3i25_sizes lin3i27_grow lin3i32_birth lin3i32_exit lin3i32_tok lin3i33_row lin3i33_ten lin3r_rules lin3x03_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e93_sweep lin3e227_relay lin3h12_route lin3e560_gap lin3e582_path lin3e512_turn lin3h15_e505_step lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3e42_fast lin3h30_ladder lin3e537_cross lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3h22_values lin3h28_place lin3e297_threshold lin3e299_loose lin3e214_end lin3e213_train lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e38_sz lin3e42_fast.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_four lin3e583_block lin3e570_row lin3e570_slots lin3e570_lift lin3e570_chain lin3e570_block lin3e570_ready lin3e565_seed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack lin3h56_stack lin3i25_sizes.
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
From L3 Require Import lin3i27_grow lin3e572_start lin3i32_tok.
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
From L3 Require Import lin3i32_exit lin3i32_birth.
Local Open Scope nat_scope.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation directGuard := lin3e626_direct.directGuard.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation merged := lin3e614_seed.merged.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Local Notation tollL := lin3e227_upper.tollL.
From L3 Require Import lin3i33_row.
Local Open Scope nat_scope.
Local Notation routePaid := lin3e583_block.routePaid.
From L3 Require Import lin3i33_ten.
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma line_less n d2 W U K h N h' N' : h<=h' -> h'+N'<=h+N ->
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K h N -> lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K h' N'.
Proof.
 intros H1 H2 (K7 & Room & Lim & EP2 & R & HU & HK).
 split;[exact K7|]. split;[intros Q0 HQ;apply Room;unfold thirdDate in *;lia|].
 split;[refine (@lin3h17_e546_cut.prior_limit true (level n) _ _ ltac:(lia) _ Lim);unfold thirdDate;lia|].
 split;[exact EP2|]. split;[exact R|]. lia.
Qed.
Local Opaque lin3h22_values.amountAt.
Section Rho.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat).
Local Notation ka := (level n).
Theorem exit_rho FbN sk pk (l:rowsT) P0 f0 u0 h z y0 t wf Pc (mid:Q*tape) :
 let N:=cnt l 1 in let D:=2*S (thirdDate h)+2 in let q:=S (Pnx Pc) in
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 1 ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 exitTok P0 (f0 u0) q t wf -> RegA Pc -> directGuard sk pk q ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists rho (a:BinNums.N) w y1 (dst:Q*tape), rho<4 /\ (2<=a)%N /\ payBand pk q (N.to_nat (a-2)) /\ mid -[tm]->+ dst /\
  farK n FbN (nextKind sk rho) (nextSize sk pk q rho) (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 1) y1 (wf a) /\ readyK ka (D+8*N).
Proof.
 intros N D q (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein V RAc DG FK.
 assert (K6:6<=ka) by lia.
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 destruct (tok_stack l true 0 0 P0 f0 u0 q y0 t wf Lk St V) as (s1 & wf1 & A4 & V4 & St4).
 pose proof (cnt_pos l 1 (le_n _)) as C1. fold N in C1,A4,V4.
 set (c1n:=N-1) in *. assert (Ec:N=S c1n) by (unfold c1n;lia). clearbody c1n.
 rewrite EP in A4,V4.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) c1n _ h _ _ _ _ _ _ _ _
   (fun i Hi=>Ein i ltac:(lia)) A4) as A4'.
 rewrite (Ein c1n ltac:(lia)) in V4.
 destruct (lin3ex6u_c_x06_w_i32_kind.tower_runK n d2 W U K FbN sk pk h c1n z y0 s1 true 0 0 mid K7
   ltac:(apply Room;unfold D,thirdDate;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia)
   Y EP2 R ltac:(lia) ltac:(lia) O A4' FK) as (w2 & c2 & Run2 & FK2 & O2 & Rd2).
 set (h4:=h+c1n) in *.
 assert (ED4:2*S (thirdDate h)+2+8*c1n=2*S (thirdDate h4)+2) by (unfold h4,thirdDate;lia).
 rewrite ED4 in FK2,Rd2.
 destruct (tok_one d2 (amK ka) h4 w2 s1 q wf1 true 0 0 RA2
   (lin3ex6u_c_h53_stack.rect_paidN d2 W (amF ka) U K (S h4) R ltac:(unfold h4;lia) ltac:(unfold h4;lia))
   O2 V4) as (s2 & wf2 & A5 & V5 & O5).
 rewrite EP2 in A5,V5.
 set (D4:=2*S (thirdDate h4)+2) in *.
 assert (Eamt:forall i, i<=3 -> rowIn d2 (amK ka) (thirdDate h4+i)=@lin3h52_chain.amtD true ka (D4+2*i)).
 { intros i Hi. rewrite (lin3ex6u_c_i32_exit.two_amount ka d2 W U K (thirdDate h4+i) R ltac:(unfold thirdDate,h4;lia)).
   f_equal. unfold D4,thirdDate. lia. }
 destruct (lin3ex6u_c_x06_w_i32_kind.root_runK n FbN sk pk 3 (rowIn d2 (amK ka)) (thirdDate h4) D4 true 0 0 w2 s2 c2 K7
   ltac:(apply Room;unfold D4,thirdDate,h4;lia) ltac:(unfold D4;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D4,thirdDate,h4;lia)
   Rd2 (fun i Hi=>Eamt i ltac:(lia)) A5 FK2) as (c3 & Run3 & FK3 & Rd3).
 set (D5:=D4+2*3) in *.
 rewrite (Eamt 3 (le_n _)) in V5. fold D5 in V5. rewrite (@lin3h52_chain.amtD_eq true) in V5.
 destruct (@lin3ex6u_c_x03_u_i32_root.tok_root true ka D5 _ q s2 wf2 ltac:(lia) (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia))
   ltac:(exact I)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D5,D4,thirdDate,h4;lia)
   Rd3 V5) as (V6 & Bl & Rd6).
 destruct V6 as (d & ds & row & ss & Ed & Sh & Ej & Ez & Ew).
 rewrite (@lin3h52_chain.rowD_eq true) in FK3. rewrite Ez in FK3.
 rewrite (lin3h52_chain.due_lineT ka) in Sh,Ew.
 set (Q5:=2*D5+3) in *.
 assert (Sh':shortPath d ds row ss (balanceAt ka (17+8*Q5) (2+2*Q5))) by exact Sh.
 assert (Ew':forall a, zoneT (d::ds) (cleared (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)) a) []=
   @lin3h15_e505_step.line true ka (2*(D5+2)) (startRow (D5+2) (@lin3h17_e512_turn.refund true ka D5)) (wf2 a))
   by (intro a;symmetry;exact (Ew a)).
 pose proof (lin3h61_kind.exit_kind n FbN Q5 d ds row ss c3 sk pk Pc) as XK.
 cbv zeta in XK. rewrite Ej in XK.
 destruct (XK Ed RAc eq_refl DG ltac:(intros _;unfold Q5;lia)
   ltac:(apply Room;unfold Q5,D5,D4,thirdDate,h4;lia) Sh' FK3) as (a & c4 & A2 & PB & Run4 & FK4).
 rewrite (Ew' a) in FK4. replace (S Q5) with (2*(D5+2)) in FK4 by (unfold Q5;lia).
 pose proof (Bl a true 0 0) as B3.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) B3)) as B3'.
 destruct (lin3h61_kind.near_kind n FbN _ _ (2*(D5+2)) 3 true 0 _ true _ c4
   ltac:(change (lin3e368_origin.origin true) with 1;lia)
   ltac:(apply Room;unfold D5,D4,thirdDate,h4;lia) B3' FK4) as (c5 & Run5 & FK5).
 assert (EDf:D+8*N=D5+2) by (unfold D,D5,D4,thirdDate,h4;lia).
 assert (Ehf:h+N=S h4) by (unfold h4;lia).
 exists (bres (lin3e626_leaf.leafReading (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)))),a,(wf2 a),(wf1 a),c5.
 split;[destruct (bres_spec (lin3e626_leaf.leafReading (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)))) as (dd & _ & Hb);exact Hb|].
 split;[exact A2|]. split;[exact PB|]. split.
 { apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run2 Run3)).
   exact (progress_evstep_trans _ _ _ _ Run4 Run5). }
 rewrite EDf. split.
 { unfold lin3h52_chain.rowD. replace (D5+2-2) with D5 by lia.
   replace (2*(D5+2)+3) with (2*D5+7) in FK5 by lia. replace (2*(D5+2)+3) with (2*D5+7) by lia. exact FK5. }
 split;[rewrite Ehf;exact (O5 a)|]. split;[exact (St4 a)|].
 replace (D5+2-2) with D5 by lia. exact Rd6.
Qed.
End Rho.
Section Ten.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrBornK := (lin3i33_ten.irrBornK n d2 dsc).
Local Notation irrArmed := (lin3i33_ten.irrArmed n d2 dsc).
Local Notation irrOverWord := (lin3i33_ten.irrOverWord n d2 dsc).
Local Notation irrTen := (lin3i33_ten.irrTen n d2 dsc).
Local Notation towerTen := (lin3ex6u_c_i33_ten.towerTen n d2 dsc).
Local Notation ten_linked := (lin3ex6u_c_i33_ten.ten_linked n d2 dsc).
Local Notation ten_clock := (lin3ex6u_c_i33_ten.ten_clock n d2 dsc).
Local Notation ten_bottom := (lin3ex6u_c_i33_ten.ten_bottom n d2 dsc).
Local Notation kind_three := (lin3ex6u_c_i33_ten.kind_three dsc).
Local Notation armed_facts := (lin3ex6u_c_i33_ten.armed_facts n d2 dsc).



Local Notation ten_rects := (lin3i33_ten.ten_rects n d2 dsc).

Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Local Notation lowD := (lin3i27_grow.lowD d2 dsc).
Local Notation lowR := (lin3i27_grow.lowR n d2 dsc).
Theorem irr_born FbN m kd e1 (mid:Q*tape) :
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (8*4^m-3) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m ->
 rowP C (S (S m))+6<=e1 ->
 irrFailed n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrBornK FbN m kd e1 dst.
Proof.
 intros L T He (sk & pk & tt & a & z & y1 & w & FK & KC & A2 & Bt & O & St & E & Rd).
 pose proof (pow4_pos m) as Pm.
 pose proof T as T'. destruct T as (T & LA & IB).
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (dn:=dsc m) in *. set (rn:=bT m) in *. set (P:=dP dn) in *.
 assert (EC1:Pnx P=rowP C (S (S m))) by (rewrite EP;reflexivity).
 assert (Tt:rowP C (S (S m))+4<=tt).
 { destruct KC as [(_ & _ & H1 & H2)|[(_ & _ & H1 & H2)|(_ & _ & H1 & H2)]];lia. }
 rewrite <-EC1 in Tt.
 assert (HG:(tollL (Pnx P)+4100+9*p4 (S (Pnx P))<=Z.of_N (a-2))%Z).
 { pose proof (lin3e299_loose.toll_room (Pnx P) (proj2 (proj2 RA))) as TR.
   pose proof (lin3h12_route.four_le (S (Pnx P)+3) tt ltac:(lia)) as F4.
   rewrite p4plus in F4. change (p4 3) with 64%Z in F4. pose proof (four_pos (S (Pnx P))). lia. }
 destruct (long_gate dn rn (a-2) RA (Pay0 0 ltac:(lia)) HG) as (G0 & Toll & Band).
 destruct (birth_longD dn rn (a-2) w true 0 0 RA G0 Toll E) as (z' & Act & E9).
 assert (O9:overRow dn rn 0 z' (singleton (Pnx P) (sentAt dn rn 5 (a-2)))).
 { unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv dn rn 0 (Pay0 0 ltac:(lia))))). exact E9. }
 pose proof (tower_linked n d2 dsc m T' m 0 ltac:(lia)) as Lk9. fold dn rn P in Lk9.
 pose proof (tower_bottom n d2 dsc m T' EP2) as Bot. fold dn P in Bot.
 pose proof (tower_clock n d2 dsc m T') as Clk. fold dn rn in Clk.
 set (l0:=rU 0 m) in *.
 assert (Cn:forall q, cnt l0 q=4^m*q) by (intro q;unfold l0;apply rows_cnt).
 remember (4^m) as q4 eqn:Eq4.
 assert (Lk4:linked (moved l0 5) P (rowIn dn rn) 5 4).
 { apply (linked_moved l0 P (rowIn dn rn) 0 5 4). apply linkedC_linked. exact Lk9. }
 assert (Bot4:botP (moved l0 5) P=Pnx (dP d2)) by (rewrite botP_moved;exact Bot).
 pose proof (botU_moved l0 0 5) as BU. change (0+5) with 5 in BU.
 assert (Ein:forall i, i<cnt (moved l0 5) 4 ->
   botF (moved l0 5) (rowIn dn rn) (botU (moved l0 5) 5+i)=childClock d2 (amK ka) (8*q4-3+i)).
 { intros i Hi. rewrite cnt_moved,Cn in Hi. rewrite botF_moved,BU,Cn.
   replace (botU l0 0+q4*5+i) with (botU l0 0+(q4*5+i)) by lia. rewrite Clk by lia. f_equal. lia. }
 assert (L4:lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (8*q4-3) (cnt (moved l0 5) 4)).
 { rewrite cnt_moved,Cn. replace (q4*4) with (4*q4) by lia. exact L. }
 destruct (lin3ex6u_c_x06_w_i32_kind.irr_stackK n d2 W U K FbN sk pk (moved l0 5) P (rowIn dn rn) 5 (8*q4-3) 4 z y1 w z' true 0 0 mid
   L4 Rd O St Lk4 Bot4 Ein Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (5+4) with 9 in St2.
 pose proof (stack_snoc _ _ _ _ _ _ _ St2 O9) as St3.
 pose proof (rows_moved n d2 dsc m 0) as RM. change (0+m) with m in RM. fold l0 dn rn in RM. rewrite RM in St3.
 assert (Eh:8*q4-3+q4*4=3*4^S m-3) by (rewrite (Nat.pow_succ_r' 4 m),<-Eq4;lia).
 assert (ED:2*S (thirdDate (8*q4-3))+2+8*(q4*4)=2*S (thirdDate (3*4^S m-3))+2)
   by (rewrite <-Eh;unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2. subst P. cbv zeta in Band. rewrite EC1 in St3,Band.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,a,w2,y2. exists (sentAt dn rn 5 (a-2)).
 split;[exact FK2|]. split;[exact KC|]. split;[exact A2|]. split;[exact Bt|].
 split;[rewrite <-EP;exact Band|]. split;[exact O2|]. split;[exact St3|exact Rd2].
Qed.
Theorem irr_armed FbN m kd e1 Wf Uf Kf (mid:Q*tape) :
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^(S m)-3) (2*4^(S m)) -> towerTen m 10 Wf Uf Kf ->
 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrBornK FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrArmed FbN m kd e1 dst.
Proof.
 intros L T He1 He2 (sk & pk & tt & a & z & y0 & u & FK & KC & A2 & Bt & Bu & O & St & Rd).
 pose proof T as (EPs & Tr & In0 & Rf & HUf & HKf).
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (f:=dsc (S m)) in *. set (g:=rowIn f (bT (S m))).
 assert (EC1:dP f=rowP C (S (S m))) by exact (EPs (S m) (le_n _)).
 pose proof Rf as (_ & HR & _).
 destruct (kind_three _ _ _ _ _ KC) as (_ & Ht & Hp & _).
 assert (Lo:(p4 tt<=3*(u-tollL (dP f)) /\ u-tollL (dP f)<=96*p4 tt)%Z).
 { rewrite EC1. change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in *.
   set (Pm:=rowP C (S m)) in *.
   assert (RS:RegSz (Pnx Pm)) by (rewrite <-EC1;exact (proj1 HR)).
   pose proof (lin3e299_loose.toll_room (Pnx Pm) RS) as TR.
   pose proof (proj2 (costs_positive (Pnx Pm) RS)) as TP.
   pose proof (lin3h12_route.four_le (S (Pnx Pm)+3) tt ltac:(lia)) as F4.
   rewrite p4plus in F4. change (p4 3) with 64%Z in F4.
   pose proof (lin3h12_route.four_le Pm (S (Pnx Pm)) ltac:(unfold Pnx;lia)) as F5.
   pose proof (four_pos Pm). lia. }
 destruct (armed_facts m 10 Wf Uf Kf u kd sk pk tt e1 T He1 He2 KC Lo)
   as (_ & _ & _ & _ & Sd & LA & B1 & _).
 fold f g in Sd,LA,B1.
 assert (Ri1:Rise (dP f) (g 0) (singleton (dP f) u) (merged (dP f) (g 0) u)).
 { destruct Sd as [_ Sd]. exact (lin3h28_place.loose_merge f (g 0) u LA ltac:(lia) ltac:(lia)). }
 assert (Act:routeActionsD (dP f) g 0 2 true 0 0 (singleton (dP f) u) true 0 0 (readyPair (dP f) (g 0) (g 1) u)).
 { exists true,0,0,(merged (dP f) (g 0) u).
   split;[exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri1))|].
   exists true,0,0,(readyPair (dP f) (g 0) (g 1) u).
   split;[exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _
     (proj1 (lin3e619_place.arm_pair f (g 0) (g 1) u Sd LA B1))))|]. repeat split;reflexivity. }
 pose proof (ten_linked m 10 Wf Uf Kf T (S m) 0 eq_refl) as Lk. fold f g in Lk.
 pose proof (ten_bottom m 10 Wf Uf Kf T EP2) as Bot. fold f in Bot.
 pose proof (ten_clock m 10 Wf Uf Kf T) as Clk. fold f g in Clk.
 set (l:=rU 0 (S m)) in *.
 assert (Cn:forall q, cnt l q=4^(S m)*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos (S m)) as Pq. remember (4^(S m)) as Q4 eqn:Eq4.
 rewrite <-EC1 in St.
 destruct (lin3ex6u_c_x06_w_i32_kind.irr_stackK n d2 W U K FbN sk pk l (dP f) g 0 (3*Q4-3) 2 z y0 _ _ true 0 0 mid
   ltac:(rewrite Cn;replace (Q4*2) with (2*Q4) by lia;exact L) Rd O St (linked_less _ _ _ _ 10 2 ltac:(lia) Lk) Bot
   ltac:(intros i Hi;rewrite Cn in Hi;apply Clk;lia) Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite Cn in FK2,O2,Rd2.
 assert (Eh:3*Q4-3+Q4*2=5*Q4-3) by lia.
 assert (ED:2*S (thirdDate (3*Q4-3))+2+8*(Q4*2)=2*S (thirdDate (5*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,w2,y2. exists u. cbv zeta. rewrite <-Eq4. fold f g. rewrite <-EC1.
 split;[exact FK2|]. split;[exact KC|]. split;[exact Lo|]. split;[exact O2|]. split;[exact St2|exact Rd2].
Qed.
Theorem irr_over FbN m kd e1 Wf Uf Kf (mid:Q*tape) :
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (5*4^(S m)-3) (4^(S m)) -> towerTen m 10 Wf Uf Kf ->
 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrArmed FbN m kd e1 mid ->
 exists dst, mid -[tm]->+ dst /\ irrOverWord FbN m kd e1 dst.
Proof.
 intros L T He1 He2 (sk & pk & tt & z & y0 & u & FK & KC & Lo & O & St & Rd).
 pose proof T as (EPs & Tr & In0 & Rf & HUf & HKf).
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (armed_facts m 10 Wf Uf Kf u kd sk pk tt e1 T He1 He2 KC ltac:(rewrite (EPs (S m) (le_n _));exact Lo))
   as (HR & EC1 & E22 & E5 & Sd & LA & B1 & Pr & S0 & XT).
 set (f:=dsc (S m)) in *. set (g:=rowIn f (bT (S m))) in *.
 destruct (kind_three _ _ _ _ _ KC) as (K3 & Ht & Hp & Hq).
 assert (DG:directGuard sk pk (S (Pnx (dP f)))).
 { apply (lin3h61_kind.guard_three sk pk (S (Pnx (dP f))) e1 E22 ltac:(lia)
     ltac:(rewrite EC1;change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in *;unfold Pnx in *;lia) K3). }
 pose proof (ten_linked m 10 Wf Uf Kf T (S m) 0 eq_refl) as Lk. fold f g in Lk.
 pose proof (ten_bottom m 10 Wf Uf Kf T EP2) as Bot. fold f in Bot.
 pose proof (ten_clock m 10 Wf Uf Kf T) as Clk. fold f g in Clk.
 set (l:=rU 0 (S m)) in *.
 assert (Cn:forall q, cnt l q=4^(S m)*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos (S m)) as Pq. remember (4^(S m)) as Q4 eqn:Eq4.
 pose proof (botU_moved l 0 2) as BU. change (0+2) with 2 in BU.
 rewrite <-EC1 in St.
 destruct (exit_rho n d2 W U K FbN sk pk (moved l 2) (dP f) g 2 (5*Q4-3) z y0 _ _ (dP f) mid
   ltac:(rewrite cnt_moved,Cn;replace (Q4*1) with Q4 by lia;exact L) Rd O St
   (linked_moved l (dP f) g 0 2 1 (linked_less _ _ _ _ 10 3 ltac:(lia) Lk))
   ltac:(rewrite botP_moved;exact Bot)
   ltac:(intros i Hi;rewrite cnt_moved,Cn in Hi;rewrite botF_moved,BU,Cn;
         replace (botU l 0+Q4*2+i) with (botU l 0+(Q4*2+i)) by lia;rewrite Clk by lia;f_equal;lia)
   XT HR DG FK) as (rho & a & w2 & y2 & dst & Hr & A2 & PB & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (2+1) with 3 in St2.
 assert (Eh:5*Q4-3+Q4*1=6*Q4-3) by lia.
 assert (ED:2*S (thirdDate (5*Q4-3))+2+8*(Q4*1)=2*S (thirdDate (6*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 pose proof (lin3ex6u_c_i33_row.merged_paid f Wf (childClock (dsc m) (bT m)) Uf Kf Rf HUf HKf u pk a Pr S0 PB) as E3.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,rho. exists (N.to_nat (a-2)). exists w2,y2. eexists. cbv zeta. rewrite <-Eq4.
 change (rowP C (S (S (S m)))) with (Pnx (rowP C (S (S m)))). rewrite <-EC1.
 split;[exact KC|]. split;[exact Hr|]. split;[exact PB|]. split;[exact FK2|]. split;[exact O2|].
 split;[exact St2|]. split;[exact E3|exact Rd2].
Qed.
End Ten.
