(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e103_to_xv8_ftr e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e17_to_f74_low
 e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child e229_to_e233_mark
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e234_to_h08_back e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e261_to_e355_merge e267_to_e581_range e272_to_h69_last e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e305_to_e311_small
 e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_w08_pow
 e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e51_to_e111_item e522_to_e566_weight e536_to_e564_small e547_to_h17_limit e558_to_h89_step e565_to_exv_law e570_to_e617_path
 e577_to_h36_gate e583_to_e619_place e586_to_e762_edge e629_to_e636_short e630_to_e674_lift e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit
 e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e714_to_x04_gap e725_space_to_space e732_to_v12_mid
 e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e774_to_xf2_cut e83_to_e89_tokj e84_to_e714_step
 ex6_to_h24_blank ex6u_to_i31_tower ex6u_to_xb1_scan exv_to_exv_rows f17_to_h93_rows f56_to_xe5_cut h09_to_h50_depth h17_to_h17_e595_range
 h20_to_h30_restart h23_to_h61_band h32_to_x21_row h68_to_x12_v_i40_rows i03_to_v13_slot i04_to_v06_grow i12_to_w12_guards i24_to_x05_three
 i32_to_i35_ten v18_to_w43_level v20_to_xm9_room.
From L3 Require lin3w08_guard.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation limit := lin3e714_train.limit.

Module lin3ex6u_y01h_rows.
Import Znumtheory Zpow_facts lin3e9_unit lin3e221_loop lin3e41_tow lin3h30_ladder lin3e549_gate lin3e39_inst lin3e27_geo lin3h17_e546_gate
 lin3h22_values lin3e227_upper lin3e41_fin lin3e302_pure lin3e38_lvl lin3h32_line lin3h32_rows lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower
 lin3i40_rows lin3i40_toll.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Local Opaque lin3h22_values.amountAt Z.pow lin3e83_law.pK.
Definition Uf (Hf qf:nat->nat) (j:nat) : nat := (8+4*Hf j+qf j)%nat.
Definition dt (Hf qf:nat->nat) (j:nat) : nat := (thirdDate (Hf j)+qf j)%nat.
Definition Mf (h2x:nat) (Hf:nat->nat) (j:nat) : nat := match j with O => h2x | S i => Hf i end.
Definition U2 (h2x q2:nat) : nat := (8+4*h2x+q2)%nat.
Definition dt2 (h2x q2:nat) : nat := (thirdDate h2x+q2)%nat.
Definition rowW (ka j:nat) : Z := match j with O => TBL ka | S i => WG ka i end.
End lin3ex6u_y01h_rows.

Module lin3i41_bridge.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3e93_sweep lin3e223_place lin3e41_tow lin3e20_zone lin3e34_tr.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation present := lin3e570_row.present.
Local Notation routeActions := lin3e583_pass.routeActions.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation suffix := lin3e626_kind.suffix.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation rowP := lin3i25_sizes.rowP.
Local Opaque lin3e227_relay.balanceAt.
Fixpoint risenOver (l:rowsT) (qs:list nat) (z t:list lev) : Prop :=
 match l with
 | [] => z=t
 | (d,r,h)::l' =>
    present d r (thirdDate (h+tcnt l' (List.tl qs))+List.hd 0 qs) z /\
    lin3e551_read.visible z=cutFields d r (h+tcnt l' (List.tl qs)) (List.hd 0 qs) /\
    risenOver l' (List.tl qs) (List.tl z) t
 end.
Theorem tie_actionsN (l:rowsT) : forall qs P g u z t a p,
 tieOK l qs P g u -> stackOver l z t ->
 exists w, routeActions P g u (tcnt l qs) a p z a p w /\ risenOver l qs w t.
Proof.
 induction l as [|[[d r] h] l IH];intros qs P g u z t a p OK St.
 - exists z. cbn [lin3i37_bridge.tcnt routeActions risenOver]. cbn in St. split;[repeat split|exact St].
 - cbn [lin3i37_bridge.tieOK] in OK. destruct OK as (EP & Eu & Eg & RA & Pay & Hq & Fu & OK'). destruct St as (y & O & St').
   destruct (IH (List.tl qs) _ _ _ y t a p OK' St') as (w1 & A1 & Rs1).
   destruct (lin3e583_chain.route_chain d r h _ z y a p a p w1 RA Pay O A1) as (w2 & A2 & O2).
   destruct O2 as (Pz & Ez & Tz).
   destruct (lin3i38_kept.risesK d r _ _ w2 (List.hd 0 qs) a p Hq Fu Pz Ez) as (w3 & A3 & P3 & T3 & V3).
   exists w3. split.
   + subst P u. apply (lin3i37_bridge.actions_ext _ (rowIn d r) g);[intro i;symmetry;apply Eg|].
     cbn [lin3i37_bridge.tcnt]. rewrite lin3i36_visit.third_add in A3.
     exact (lin3e583_pass.route_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ A2 A3).
   + cbn [risenOver]. split;[exact P3|]. split;[exact V3|]. rewrite T3,Tz. exact Rs1.
Qed.
Theorem tie_runN (B:lin3e636_ports.visitState) (l:rowsT) qs P g M u R z t c :
 visitsV P g M B -> tieOK l qs P g u -> stackOver l z t -> B R u z c ->
 u+tcnt l qs<=M -> 0<tcnt l qs ->
 exists w dst, c -[tm]->+ dst /\ B R (u+tcnt l qs) w dst /\ risenOver l qs w t.
Proof.
 intros (_ & Flat & _) OK St H HM Hp.
 destruct (tie_actionsN l qs P g u z t false 0 OK St) as (w & A & Rs).
 destruct (Flat R u z c _ false 0 w HM Hp H A) as (dst & Run & End).
 exists w,dst. exact (conj Run (conj End Rs)).
Qed.
Lemma present_row d r h z : present d r h z ->
 exists G a b, z=lin3e34_tr.lvOf (dP d) (lin3e530_ledger.ledger (dlam d) (dkap d) r h (h/2),G,a,b)::List.tl z /\
  lin3e551_read.visible z=(h/2,G,a,b).
Proof.
 intros (L & _). destruct (lin3e569_track.ledger_shape _ _ _ _ _ _ L) as (G & a & b & t & E & _). subst z.
 exists G,a,b. split;[reflexivity|]. rewrite lin3e551_read.visible_row.
 unfold lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
Qed.
Local Opaque lin3h22_values.amountAt.
Section Start.
Variable (n:nat).
Local Notation C := (Pnx (lin3e223_place.upperP (level n))).
Definition farTen (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (R:list run) (v:nat) : Prop :=
 let C2:=rowP C (S (S (S m))) in
 exists sk pk tt rho, kindCase kd sk pk tt e1 /\ rho<4 /\ payBand pk (S C2) v /\
  suffix (nextKind sk rho) (nextSize sk pk (S C2) rho)=den R 0inf.
End Start.
End lin3i41_bridge.

Module lin3i41_tenf.
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3h12_route lin3e41_tow lin3e536_flow lin3e306_gap lin3e20_zone lin3e223_place
 lin3h17_e512_turn lin3e525_tick lin3h22_values lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_chain lin3e565_seed lin3e551_read
 lin3h50_bridge lin3h50_lift lin3h53_stack lin3i25_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Import lin3i27_grow lin3e570_quiet lin3i33_row lin3i33_ten.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation atTen := lin3e640_stop.atTen.
Definition tenFields (f:ldat) (r:Z) : lin3e257_budget.fields :=
 ((7+3)/2,sixGap (dP f),Some (feeAt f r 7),Some (savedAt f r 7 (keptAt f r 3))).
Section TenF.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Definition irrTenF (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=13*4^(S m)-3 in let D:=2*S (thirdDate h)+2 in let C2:=rowP C (S (S (S m))) in
 exists sk pk tt rho v z y0 w,
  kindCase kd sk pk tt e1 /\ rho<4 /\ payBand pk (S C2) v /\
  farK n FbN (nextKind sk rho) (nextSize sk pk (S C2) rho) (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y0 /\ stackOver (moved (rU 0 (S m)) 10) y0 w /\
  (atTen (dsc (S m)) (bT (S m)) 3 v w /\ lin3e551_read.visible w=tenFields (dsc (S m)) (bT (S m))) /\ readyK ka D.
End TenF.
Import lin3e532_budget lin3h12_route lin3e560_gap lin3e582_path lin3e233_mark lin3e233_train lin3e281_clear lin3e279_rows lin3e521_scale lin3e242_fall
 lin3e306_contact lin3e520_gaps lin3e226_space lin3h30_ladder lin3e537_cross lin3e20_zone lin3h17_e546_gate lin3e227_upper lin3e583_four
 lin3e583_block lin3e572_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Section MergedF.
Variables (f:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : lin3x17_row.rowRect f W x U K.
Hypothesis HU : 9<=U.
Hypothesis HK : 4<=K.
Local Notation P := (dP f).
Local Notation r := (x 0).
Local Notation g := (rowIn f r).
Theorem ten_blockF (v pk:nat) z (a:bool) (p y:nat) :
 RegA (Pnx P) -> 20<=pk -> pk+6<=S (Pnx P) -> payBand pk (S (Pnx P)) v ->
 emptySlots f r 3 (N.of_nat v) z [] ->
 exists w, routeActionsD P g 3 7 a p y z a p y w /\ atTen f r 3 v w /\
  lin3e551_read.visible w=tenFields f r.
Proof.
 intros RC L20 L6 Pay E.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (Fu:forall i, i<=9 -> rowFund f r i).
 { intros i Hi. apply (lin3ex6u_c_h50_bridge.rect_fund f W x U K R i ltac:(lia)).
   pose proof (Nat.Div0.div_le_mono i 9 2 Hi) as Hd. change (9/2) with 4 in Hd. lia. }
 pose proof (lin3ex6u_c_h50_bridge.rect_hit f W x U K R 1 ltac:(lia) ltac:(lia)) as Hh. cbv zeta in Hh.
 change (2*1+1+3) with 6 in Hh. change (2*1+1) with 3 in Hh.
 assert (FF:lin3e630_seed.fourFund f r 3).
 { split;[intros i Hi;apply Fu;lia|exact (proj1 Hh)]. }
 destruct (lin3e630_seed.payment_gate f r 3 v pk HR L20 L6 Pay FF) as [G N1].
 set (u:=sentAt f r 3 (N.of_nat v)) in *.
 destruct (action_still _ _ _ _ _ _ _ _ (lin3e572_nine.new_single P p u HR N1) eq_refl) as (Ri & _).
 destruct (odd_fourD f r 3 _ z a p y [] a p y _ HR eq_refl G E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))) as (w1 & A1 & (P7 & V7 & T7)).
 destruct (row_three f r 7 _ w1 a p (fun i Hi=>Fu i ltac:(lia)) P7 V7) as (w & A2 & P10 & T10 & V10).
 rewrite (lin3e630_odd.odd_slots f r 7 _ eq_refl) in V10.
 exists w. split;[|split].
 - exact (lin3h12_route.actions_joinD _ _ 4 3 3 _ _ _ _ _ _ _ _ _ _ _ _ A1 (proj2 (rows_still _ _ _ _ _ _ _ _ _ y A2))).
 - unfold atTen. cbv zeta. fold u.
   split;[exact P10|]. split;[rewrite V10;reflexivity|]. split;[rewrite T10;exact T7|].
   split;[exact N1|]. split.
   + unfold lin3e306_gap.short_gap,narrowSeed in *. lia.
   + intros x0 t0. exact (lin3e536_block.no_upper_merge (Pnx P) u x0 t0 RC N1).
 - exact V10.
Qed.
End MergedF.
Import lin3r_rules lin3e35_kap lin3f07_parent lin3h12_route lin3e306_contact lin3e20_zone lin3e570_ready lin3i25_band lin3i27_grow lin3i32_tok
 lin3i32_exit lin3i33_ten.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation scales5 := lin3e249_guard.scales5.
Section TenF.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrTenF := (lin3i41_tenf.irrTenF n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_tenF FbN m kd e1 Wf Uf Kf (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (6*4^(S m)-3) (7*4^(S m)) -> lin3i33_ten.towerTen n d2 dsc m 10 Wf Uf Kf ->
 RegA (rowP C (S (S (S m)))) -> 22<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrOverWord n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrTenF FbN m kd e1 dst.
Proof.
 intros L T RC E22 He2 (sk & pk & tt & rho & v & z & y0 & w & KC & Hr & PB & FK & O & St & E3 & Rd).
 pose proof T as (EPs & Tr & In0 & Rf & HUf & HKf).
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (f:=dsc (S m)) in *. set (g:=rowIn f (bT (S m))).
 assert (EC1:dP f=rowP C (S (S m))) by exact (EPs (S m) (le_n _)).
 change (rowP C (S (S (S m)))) with (Pnx (rowP C (S (S m)))) in *. rewrite <-EC1 in *.
 destruct (lin3i33_ten.kind_three dsc _ _ _ _ _ KC) as (K3 & Ht & Hp & Hq).
 destruct (lin3i41_tenf.ten_blockF f Wf (childClock (dsc m) (bT m)) Uf Kf Rf HUf HKf v pk w true 0 0 RC ltac:(lia) ltac:(lia) PB E3)
   as (w' & Act & AT & VF).
 pose proof (lin3i33_ten.ten_linked n d2 dsc m 10 Wf Uf Kf T (S m) 0 eq_refl) as Lk. fold f g in Lk.
 pose proof (lin3i33_ten.ten_bottom n d2 dsc m 10 Wf Uf Kf T EP2) as Bot. fold f in Bot.
 pose proof (lin3i33_ten.ten_clock n d2 dsc m 10 Wf Uf Kf T) as Clk. fold f g in Clk.
 set (l:=rU 0 (S m)) in *.
 assert (Cn:forall q, cnt l q=4^(S m)*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos (S m)) as Pq. remember (4^(S m)) as Q4 eqn:Eq4.
 pose proof (botU_moved l 0 3) as BU. change (0+3) with 3 in BU.
 destruct (lin3i32_kind.irr_stackK n d2 W U K FbN _ _ (moved l 3) (dP f) g 3 (6*Q4-3) 7 z y0 _ _ true 0 0 mid
   ltac:(rewrite cnt_moved,Cn;replace (Q4*7) with (7*Q4) by (clear;lia);exact L) Rd O St
   (linked_moved l (dP f) g 0 3 7 Lk)
   ltac:(rewrite botP_moved;exact Bot)
   ltac:(intros i Hi;rewrite cnt_moved,Cn in Hi;rewrite botF_moved,BU,Cn;
         replace (botU l 0+Q4*3+i) with (botU l 0+(Q4*3+i)) by (clear - l;lia);rewrite Clk by (clear - Hi;lia);f_equal;(clear - Eq4 Pq;lia))
   Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (3+7) with 10 in St2.
 assert (Eh:6*Q4-3+Q4*7=13*Q4-3) by lia.
 assert (ED:2*S (thirdDate (6*Q4-3))+2+8*(Q4*7)=2*S (thirdDate (13*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,rho. exists v. exists w2. exists y2. exists w'. cbv zeta. rewrite <-Eq4.
 change (rowP C (S (S (S m)))) with (Pnx (rowP C (S (S m)))). rewrite <-EC1.
 split;[exact KC|]. split;[exact Hr|]. split;[exact PB|]. split;[exact FK2|]. split;[exact O2|].
 split;[exact St2|]. split;[exact (conj AT VF)|exact Rd2].
Qed.
Theorem irr_fail_tenF FbN m kd e1 Wf Uf Kf (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (8*4^m-3) (44*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> lin3i33_ten.towerTen n d2 dsc m 10 Wf Uf Kf ->
 RegA (rowP C (S (S (S m)))) ->
 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrFailed n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->+ dst /\ irrTenF FbN m kd e1 dst.
Proof.
 intros L T TT RC He1 He2 F.
 pose proof (Nat.pow_succ_r' 4 m) as E4. pose proof (pow4_pos m) as Pm.
 assert (E8:8<=rowP C (S (S m))) by (change (rowP C (S (S m))) with (Pnx (rowP C (S m)));unfold Pnx;lia).
 destruct (lin3i33_ten.irr_born n d2 W U K dsc FbN m kd e1 mid (lin3i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (8*4^m-3) (4*4^m) ltac:(lia) ltac:(lia) L) T ltac:(lia) F)
   as (c1 & Run1 & F1).
 destruct (lin3i33_ten.irr_armed n d2 W U K dsc FbN m kd e1 Wf Uf Kf c1 (lin3i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (3*4^(S m)-3) (2*4^(S m)) ltac:(lia) ltac:(lia) L) TT He1 He2 F1)
   as (c2 & Run2 & F2).
 destruct (lin3i33_ten.irr_over n d2 W U K dsc FbN m kd e1 Wf Uf Kf c2 (lin3i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (5*4^(S m)-3) (4^(S m)) ltac:(lia) ltac:(lia) L) TT He1 He2 F2)
   as (c3 & Run3 & F3).
 destruct (irr_tenF FbN m kd e1 Wf Uf Kf c3 (lin3i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (6*4^(S m)-3) (7*4^(S m)) ltac:(clear - E4;lia) ltac:(clear - E4;lia) L) TT RC ltac:(clear - E8 He1;lia) He2 F3)
   as (c4 & Run4 & F4).
 exists c4. split;[|exact F4].
 apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 Run2)).
 exact (progress_evstep_trans _ _ _ _ Run3 Run4).
Qed.
Theorem irr_grown_tenF FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st Wf Uf Kf :
 let M:=ka-6 in let f:=farX e C (ka-4) in let e1:=2+v+f in
 m0<=M ->
 (forall j, m0<=j<M -> lin3i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ lin3ex6u_c_i27_grow.towerOK n d2 dsc j) ->
 lin3i27_life.lineOK n d2 W U K (3*4^M-3) (49*4^M) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc M -> lin3i33_ten.towerTen n d2 dsc M 10 Wf Uf Kf ->
 ka<=5*P0K ka ->
 creditAt res e fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> scales5 f v ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 RegA (rowP C (S (S (S M)))) -> 2*rowP C (S (S M))+9<=e1 -> e1+5<=rowP C (S (S (S M))) ->
 irrGrown n d2 dsc FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ irrTenF FbN M kd e1 dst.
Proof.
 intros M f e1 HM H L TM TT HP Cr Band Top K5 Mg Kn GO RC He1 He2 G.
 pose proof (pow4_pos M) as Pm.
 destruct (lin3i32_exit.irr_to_fail n d2 W U K dsc FbN res fc m0 y mid v r0 X kd hd bb st HM H
   (lin3i33_ten.line_less n d2 W U K (3*4^M-3) (49*4^M) (3*4^M-3) (5*4^M) ltac:(lia) ltac:(lia) L) TM HP Cr Band Top K5 Mg Kn GO G)
   as (c1 & Run1 & F1).
 destruct (irr_fail_tenF FbN M kd e1 Wf Uf Kf c1
   (lin3i33_ten.line_less n d2 W U K (3*4^M-3) (49*4^M) (8*4^M-3) (44*4^M) ltac:(clear - M;lia) ltac:(clear - M Pm;lia) L) TM TT RC He1 He2 F1)
   as (c2 & Run2 & F2).
 exists c2. split;[|exact F2]. exact (progress_trans _ _ _ _ Run1 Run2).
Qed.
End TenF.
End lin3i41_tenf.

Module lin3i41_zone.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3h22_values.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsOf := lin3i36_line.rowsOf.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation risenOver := lin3i41_bridge.risenOver.
Local Notation farTen := lin3i41_bridge.farTen.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation tenFields := lin3i41_tenf.tenFields.
Local Notation irrTenF := lin3i41_tenf.irrTenF.
Local Notation rowP := lin3i25_sizes.rowP.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section StartF.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Theorem ten_namedF FbN m kd e1 (c:Q*tape) : irrTenF n d2 dsc FbN m kd e1 c ->
 let h:=13*4^(S m)-3 in
 exists R v z y0 w, farTen n m kd e1 R v /\
  callV n FbN R (thirdDate h) z c /\ overRow d2 amK h z y0 /\
  stackOver (lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 dsc 0 (S m)) 10) y0 w /\
  atTen (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)) 3 v w /\
  lin3e551_read.visible w=tenFields (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)).
Proof.
 intros (sk & pk & tt & rho & v & z & y0 & w & KC & Hr & PB & (R & Suf & Free) & O & St & (AT & VF) & Rd) h.
 fold h in Free,O,Rd. exists R,v,z,y0,w.
 split;[exists sk,pk,tt,rho;exact (conj KC (conj Hr (conj PB Suf)))|].
 split;[|exact (conj O (conj St (conj AT VF)))].
 unfold lin3i36_line.callV. revert Free Rd. generalize (thirdDate h). intros u Free Rd.
 replace (2*u+4) with (2*S u+2) by (clear;lia). exact (conj Free Rd).
Qed.
Theorem ten_startNF FbN m kd e1 (c:Q*tape) (lc lt:rowsT) (qs:list nat) hc P g M :
 irrTenF n d2 dsc FbN m kd e1 c ->
 lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 dsc 0 (S m)) 10=lc++lt ->
 lin3i36_line.aligned ((d2,amK,13*4^(S m)-3)::lc) hc ->
 visitsV P g M (stackV (callV n FbN) ((d2,amK)::rowsOf lc)) ->
 tieOK lt qs P g hc -> hc+tcnt lt qs<=M -> 0<tcnt lt qs ->
 exists R v w t dst, c -[tm]->+ dst /\ stackV (callV n FbN) ((d2,amK)::rowsOf lc) R (hc+tcnt lt qs) t dst /\
  farTen n m kd e1 R v /\ risenOver lt qs t w /\
  atTen (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)) 3 v w /\
  lin3e551_read.visible w=tenFields (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)).
Proof.
 intros H E Al V OK HM Hp.
 destruct (ten_namedF FbN m kd e1 c H) as (R & v & z & y0 & w & Far & Cv & O & St & AT & VF).
 rewrite E in St. destruct (lin3i37_bridge.stack_split lc lt y0 w St) as (y & S1 & S2).
 assert (S0:stackOver ((d2,amK,13*4^(S m)-3)::lc) z y) by (exists y0;exact (conj O S1)).
 pose proof (lin3i36_line.stack_state _ (callV n FbN) R z y c hc Al S0 Cv) as B0.
 destruct (lin3i41_bridge.tie_runN _ lt qs P g M hc R y w c V OK S2 B0 HM Hp) as (t & dst & Run & End & Rs).
 exists R,v,w,t,dst. exact (conj Run (conj End (conj Far (conj Rs (conj AT VF))))).
Qed.
End StartF.
Lemma res_row ka j : 7<=ka -> forall y:Z, ((dlam (dscG ka (S j))*y+dkap (dscG ka (S j))) mod 4=3)%Z.
Proof.
 intros K y. cbn [lin3i31_tower.dscG].
 match goal with |- context[lin3i27_rect.rowT ?a ?b ?c ?d ?e ?f ?g ?h ?i ?k j] =>
   destruct (lin3i27_rect.row_shape a b c d e f g h i k j) as (c0 & h0 & a0 & b0 & w0 & E);rewrite E end.
 unfold lin3e267_class.descriptor. cbn [dlam dkap]. exact (lin3e735_plain.tier_residue ka _ (PeanoNat.Nat.lt_le_incl _ _ K) y).
Qed.
Lemma mod_row ka j : dP (dscG ka j) mod 4=0.
Proof.
 rewrite lin3i34_ten.dsc_size. cbn [lin3i25_sizes.rowP]. generalize (rowP (Pnx (lin3e223_place.upperP ka)) j). intro P.
 unfold Pnx. replace (4*P+8) with ((P+2)*4) by lia. apply Nat.Div0.mod_mul.
Qed.
Definition pairRow (f:ldat) (r:Z) (w:list lev) : Prop :=
 let y:=lin3e570_slots.feeAt f r 7 in
 let g:=lin3e570_slots.savedAt f r 7 (lin3e570_slots.keptAt f r 3) in
 lin3e551_read.visible w=tenFields f r /\
 dP f mod 4=0 /\ lin3e737_ramp.smallFee (dP f) y /\ lin3e722_place.priceA (dP f) y /\
 lin3e723_intro.priceB (dP f) g /\ lin3e39_sz.ChSz (dP f) /\ lin3e723_intro.residueB (dP f) g=3 /\
 lin3h101_row.tokenGap (dP f) (lin3e570_slots.keptAt f r 3) /\
 lin3e725_tag.pricesFit f r 10 5.
Import lin3e93_sweep lin3e34_tr lin3e41_fin lin3e288_reserve lin3e525_tick lin3h36_four lin3h51_adm lin3h40_route.
Theorem pair_row f W x U K (R:lin3x17_row.rowRect f W x U K)
 (Hres:forall y:Z, ((dlam f*y+dkap f) mod 4=3)%Z) (HP4:dP f mod 4=0) r0 w :
 x 0=r0 -> 9<=U -> 4<=K -> lin3e551_read.visible w=tenFields f r0 -> pairRow f r0 w.
Proof.
 intros <- HU HK V.
 pose proof (lin3i41_prices.kept_token f W x U K R Hres HP4 3 ltac:(lia) ltac:(change ((3+3)/2) with 3;lia)) as Tk.
 pose proof (lin3i41_prices.guard_pair f W x U K R Hres HP4 _ 7 Tk ltac:(lia) ltac:(lia) ltac:(change (9/2) with 4;exact HK)) as GP.
 cbv zeta in GP. destruct GP as (A & B & C & D & E).
 unfold pairRow. cbv zeta. unfold lin3e570_slots.feeAt,lin3e570_slots.savedAt.
 split;[exact V|]. split;[exact HP4|]. split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact E|]. split;[exact Tk|].
 exact (lin3i41_prices.rect_fit f W x U K R Hres HP4 10 ltac:(lia) ltac:(change (10/2) with 5;lia)).
Qed.
End lin3i41_zone.

Module lin3i41_eleven.
Import Znumtheory Zpow_facts lin3e11_inv lin3e51_wakef lin3e93_sweep lin3e41_tow lin3e20_zone lin3e536_flow lin3e42_fast lin3e525_tick lin3e306_gap.
Local Open Scope nat_scope.
Local Notation between := lin3h100_zone.between.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation pairRow := lin3i41_zone.pairRow.
Local Notation rN := lin3e105_skel.rN.
Local Opaque lin3e227_relay.balanceAt.
Definition elevenWord (f:ldat) (r:Z) (v:nat) (w:list lev) : Prop :=
 let T:=dP f in let C:=Pnx T in let p:=2*T+3 in
 let gs:=lin3e11_inv.gapsOf T (lin3e570_row.rowList f r 10) in
 let y:=lin3e570_slots.feeAt f r 7 in
 let g:=lin3e570_slots.savedAt f r 7 (lin3e570_slots.keptAt f r 3) in
 let u:=lin3e570_slots.sentAt f r 3 (N.of_nat v) in
 w=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton C u /\
 length gs=5 /\ 128<=T /\ Forall (between T T) gs /\
 between T (2*T+6) y /\ (rN y=1 \/ rN y=3) /\ bchk p g=true /\ between T (Pnx T) (g-bneed p)%N /\
 rN (g-bneed p)%N=3 /\
 lin3e536_flow.narrowSeed C u /\ lin3e306_gap.short_gap C u.
Theorem eleven_word f r v w : RegA (dP f) -> atTen f r 3 v w -> pairRow f r w -> elevenWord f r v w.
Proof.
 intros RA (Pw & _ & Tw & NS & SG & _) (V & _ & ((Ya & Yb) & Yr) & _ & Wp & _ & Wr & _ & (Ln & Fg)).
 destruct (lin3i41_bridge.present_row _ _ _ _ Pw) as (G & a & b & E & V2).
 rewrite V in V2. unfold lin3i41_tenf.tenFields in V2. injection V2 as EG Ea Eb. subst G a b.
 assert (L:128<=dP f) by (pose proof (proj1 (proj1 RA));lia).
 destruct (lin3h100_tail.word_between (dP f) _ RA L Wp) as (C1 & B1 & R1).
 unfold lin3e725_tag.pricesFit,lin3e594_prefix.passGaps,lin3e594_prefix.saved in Ln,Fg.
 unfold elevenWord. cbv zeta.
 split;[rewrite E at 1;rewrite Tw;reflexivity|].
 split;[exact Ln|]. split;[exact L|].
 split;[exact (Forall_impl _ (fun g H=>lin3h100_tail.tagged_between (dP f) g H) Fg)|].
 split;[unfold lin3e737_ramp.halfP in Yb;assert (0<=p4 (2*dP f+6))%Z by (rewrite p4_eq;apply Z.pow_nonneg;lia);unfold lin3h100_zone.between;split;lia|].
 split;[left;exact Yr|]. split;[exact C1|]. split;[exact B1|]. split;[exact (R1 Wr)|exact (conj NS SG)].
Qed.
End lin3i41_eleven.

Module lin3h69_blankG.
Import Znumtheory Zpow_facts.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Definition nextCase (s:lin3e626_kind.suffixKind) (rho e q:nat) (s':lin3e626_kind.suffixKind) (p':nat) :=
 (s=lin3e626_kind.DeathTrain /\ s'=lin3e626_kind.PlainB /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.PlainB /\ Nat.even rho=true /\ s'=lin3e626_kind.DeathTrain /\ p'+2=e+q+1) \/
 (s=lin3e626_kind.PlainB /\ Nat.even rho=false /\ s'=lin3e626_kind.FrozenV /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.FrozenV /\ Nat.even rho=true /\ s'=lin3e626_kind.PlainB /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.FrozenV /\ Nat.even rho=false /\ s'=lin3e626_kind.DeathTrain /\ p'+2=e+q+3).
Lemma next_case kd sk pk t e1 q rho : lin3h62_rows.kindCase kd sk pk t e1 ->
 nextCase sk rho e1 q (lin3e626_kind.nextKind sk rho) (lin3e626_kind.nextSize sk pk q rho).
Proof.
 intro Cs. apply (lin3h61_kind.next_three sk pk q rho e1).
 destruct Cs as [(_ & A & B & _)|[(_ & A & B & _)|(_ & A & B & _)]];[left|right;left|right;right];exact (conj A B).
Qed.
End lin3h69_blankG.

Module lin3i42_zone.
Import Individual62 lin3b2_rle lin3e20_zone lin3e41_tow lin3f27_link.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Lemma present_runs d r u z (R:list run) : lin3e570_row.present d r u z ->
 runsZ (dP d) z R=rowRuns d r u u (lin3e551_read.visible z) (runsZ (Pnx (dP d)) (List.tl z) R).
Proof.
 intro Pz. pose proof (lin3i38_kept.present_kept d r u z R Pz) as K.
 apply (lin3i38_kept.kept_word d r u u (u/2) R z _ _ (le_n u)).
 - rewrite Nat.sub_diag. exact K.
 - rewrite Nat.sub_diag. reflexivity.
Qed.
End lin3i42_zone.

Module lin3w10_size.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e227_relay lin3e223_place lin3e368_origin lin3e35_kap lin3e137_cnt.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma cntO_bounds m : 46*4^(m+2)<=6*cntA m true+3*m+28 /\ 6*cntA m true+3*m+19<=46*4^(m+2).
Proof.
 pose proof (lin3v05_front.cnt_closed m) as H. pose proof (Nat.pow_nonzero 4 (m+2) ltac:(lia)) as P.
 unfold cntA in *. revert H P. generalize (lin3e137_cnt.kL m) (4^(m+2)). intros a b. destruct (Nat.even m);intros;lia.
Qed.
Lemma mg_free mg mg' d r u m v f lo hi : lin3f10_guard.rOK mg' -> lin3f10_guard.rOK (mg'+1) ->
 Z.to_nat (mg'-536870912)+(Pnx (dP d)+39)<=lo -> lin3i42_link.rowGuardG mg d r u m v f lo hi -> lin3i42_link.rowGuardG mg' d r u m v f lo hi.
Proof. unfold lin3i42_link.rowGuardG. cbv zeta. intros A B S (_ & _ & C1 & C2 & C3 & C4 & C5 & C6 & C7 & _ & C9). exact (conj A (conj B (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj S C9)))))))))). Qed.
Lemma grow_int d r u m (t M:Z) : (u<=m)%nat -> (Z.of_nat m<=Z.of_nat u+t)%Z -> (Z.of_nat m<=M)%Z ->
 (Z.of_nat (lin3f27_link.rowGrow d r u m)<=M+t*(Z.of_nat (dP d)+3)+3*Z.of_nat (dP d)+10)%Z.
Proof.
 intros L A B. pose proof (lin3v06_grow.row_cap d r u m L) as H.
 pose proof (Nat.div_mod_eq m 2) as E1. pose proof (Nat.div_mod_eq u 2) as E2.
 assert (S:(Z.of_nat ((m-u)*(dP d+3))<=t*(Z.of_nat (dP d)+3))%Z).
 { rewrite Nat2Z.inj_mul,Nat2Z.inj_add. apply Z.mul_le_mono_nonneg_r;lia. }
 revert H E1 E2 S L B. generalize (lin3f27_link.rowGrow d r u m) ((m-u)*(dP d+3)) (m/2) (u/2) (m mod 2) (u mod 2) (t*(Z.of_nat (dP d)+3))%Z (dP d).
 intros. lia.
Qed.
End lin3w10_size.

Module lin3x12_guard.
Import Znumtheory Zpow_facts lin3e9_unit lin3f10_guard lin3e41_tow lin3e39_inst lin3e20_zone lin3e27_geo lin3e227_upper lin3e38_lvl lin3i40_toll.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Definition freeG mg d r u m v f f' : Prop := forall lo hi,(Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo)%nat -> (hi+rowGrow d r u m+4<=limit (dP d))%nat ->
 rowGuardG mg d r u m v f lo hi /\ rowFrontG d r u m v f=f'.
Definition cutFront (q:nat) := match q with 0%nat => FE | 1%nat => FV | _ => F1 end.
End lin3x12_guard.

Module lin3x14_guard.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Definition free2G mg d r u m v f f' : Prop :=
 (forall lo hi,(Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo)%nat -> (hi+rowGrow d r u m+4<=limit (dP d))%nat -> lin3v11_tierows.rowGuardG2 mg d r u m v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u m v f=f'.
Theorem free_two mg d r u m v f f' : (Pnx (dP d)+39+rowGrow d r u m+4<=limit (dP d))%nat -> lin3x12_guard.freeG mg d r u m v f f' -> free2G mg d r u m v f f'.
Proof.
 intros W H. split.
 - intros lo hi Lo Hi. exact (proj1 (lin3v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ (proj1 (H lo hi Lo Hi)))).
 - destruct (H (Z.to_nat (mg-536870912)+(Pnx (dP d)+39))%nat 0%nat (le_n _) ltac:(clear - W;lia)) as (G & E).
   rewrite (proj2 (lin3v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ G)). exact E.
Qed.
End lin3x14_guard.

Module lin3h99_nine.
Import Znumtheory Zpow_facts lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e288_reserve lin3e42_fast lin3h15_e505_step.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma word_guard (P n:nat) (G:N) (a b:Z) :
 lin3e42_fast.RegA P -> P mod 4=0 -> lin3e722_price.earlyPrice P a -> lin3e722_price.earlyPrice P b ->
 lin3e724_tok.richToken P (Z.of_N G) ->
 lin3h99_word.botGuardW P lin3f27_link.FE (n,lin3e735_fee.middleFee P b,None,Some (lin3e288_reserve.save P G a b)).
Proof.
 intros R D A B Zr. unfold lin3h99_word.botGuardW.
 pose proof (lin3e724_save.saved_price P a b (Z.of_N G) R D A B Zr) as S0. cbv zeta in S0.
 rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact D|].
 split;[exact (lin3e735_fee.middle_price P b R D B)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
Lemma two_adv ka (Q1 Q2 d:nat) (G:N) :
 @advance true ka Q2 (@advance true ka Q1 (startRow d G))=
 (S d,lin3e735_fee.middleFee (upperP ka) (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka Q2) (S d)),None,
  Some (lin3e288_reserve.save (upperP ka) G (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka Q1) d)
    (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka Q2) (S d)))).
Proof. reflexivity. Qed.
End lin3h99_nine.

Module lin3h95_root.
Import Znumtheory Zpow_facts lin3e35_kap lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque lin3e227_relay.balanceAt.
Lemma root_size k w : dP (lin3e257_measured.lowD k w)=Pnx (PK k).
Proof. reflexivity. Qed.
Lemma root_sizeL k w : dP (lin3e257_measured.lowD k w)=PL k 1.
Proof. reflexivity. Qed.
Lemma root_lam k w : dlam (lin3e257_measured.lowD k w)=lamT 0.
Proof. reflexivity. Qed.
Lemma root_kap k w : dkap (lin3e257_measured.lowD k w)=kapT k 0.
Proof. reflexivity. Qed.
End lin3h95_root.

Module lin3h99_price.
Import Znumtheory Zpow_facts lin3e27_geo lin3e38_k2 lin3e38_fin lin3e35_kap lin3e223_place lin3h15_e504_hist lin3e20_zone lin3e42_fast
 lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma early_gen (k v:nat) :
 7<=k -> 2<=v -> @lin3h17_e546_gate.rootLimit true k v ->
 lin3e722_price.earlyPrice (upperP k)
   (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k v) (lin3e259_index.markerAt 2 v)).
Proof.
 intros K7 L U. assert (K6:6<=k) by lia.
 set (m:=lin3e259_index.markerAt 2 v).
 assert (J:m<v) by (unfold m,lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 assert (E:lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k v) m=
   lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m).
 { rewrite (lin3h70_root.bottom_priceL true k v m K6). symmetry. exact (@lin3h15_e505_pay.mark_out true k v m K6). }
 rewrite E. clear E.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Vi & Ra).
 split.
 { pose proof (lin3e669_align.floor_value _ _ v m Vi ltac:(lia)) as H.
   change (lin3e38_fin.lo2K k<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m)%Z in H.
   unfold lin3e38_fin.lo2K in H. lia. }
 split.
 - pose proof (proj1 (@lin3h17_e546_gate.limit_iff true k v K6) U) as H.
   unfold lin3h17_e546_band.fitsLast in H. fold m in H.
   rewrite (eq_trans (lin3h70_root.bottom_priceL true k v m K6)
     (@lin3h15_e504_hist.written_value true k (S v) m K6 ltac:(lia))).
   unfold lin3e38_fin.M2K in H. unfold upperP.
   revert H. generalize (@lin3h15_e504_hist.old true k (S v) m). generalize (Pnx (PK k)). clear. intros P x H.
   pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
 - destruct v as [|v];[lia|].
   pose proof (lin3e714_digit.payment_digit k ltac:(lia)) as B.
   rewrite (lin3e665_align.aged_mark _ _ v m (proj1 Vi) ltac:(lia)).
   change ((lam2*lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m+kap2K k) mod 4=3)%Z.
   revert B. generalize (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m) (kap2K k). unfold lam2. clear. intros. lia.
Qed.
Lemma back_token (P:nat) (t:Z) : lin3e724_tok.richToken P (t-2) -> lin3e724_tok.richToken P (Z.of_N (Z.to_N t-2)).
Proof.
 intro H. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. destruct H as ((A & B) & C).
 assert (E:Z.of_N (Z.to_N t-2)=(t-2)%Z) by lia. rewrite E. exact (conj (conj A B) C).
Qed.
Lemma tops (d:nat) :
 S d=lin3e259_index.markerAt 2 (2*d+1) /\ S d=lin3e259_index.markerAt 2 (2*d+2) /\
 S (S d)=lin3e259_index.markerAt 2 (2*d+3) /\ d+2=lin3e259_index.markerAt 2 (2*(d+2)) /\
 S (d+2)=lin3e259_index.markerAt 2 (2*d+5).
Proof.
 unfold lin3e259_index.markerAt.
 repeat split;match goal with |- _=_+?a/2 =>
   pose proof (Nat.div_mod a 2 ltac:(lia));pose proof (Nat.mod_upper_bound a 2 ltac:(lia));lia end.
Qed.
Lemma refund_gen (k d:nat) :
 lin3e42_fast.RegA (upperP k) -> upperP k mod 4=0 ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k (2*d+1)) (S d)) ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k (2*d+2)) (S d)) ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k (2*d+3)) (S (S d))) ->
 lin3e724_tok.richToken (upperP k) (Z.of_N (@lin3h17_e512_turn.refund true k d)).
Proof.
 intros R D A B C. apply back_token. exact (lin3e724_tok.returned_band (upperP k) _ _ _ R D A B C).
Qed.
End lin3h99_price.

Module lin3i43_rslot.
Import Znumtheory Zpow_facts lin3e35_kap lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e42_fast lin3h15_e505_step
 lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3e227_relay.balanceAt.
Section RootSlot.
Variables k m : nat.
Hypothesis K : 7<=k.
Local Notation DL := (2*m+4).
Hypothesis Lim : forall Q, Q<=2*DL+5 -> RLt k Q.
Local Notation rfd D := (@lin3h17_e512_turn.refund true k D).
Local Notation rootRow := (@advance true k (2*DL+5) (@advance true k (2*(DL+2)) (startRow (DL+2) (rfd DL)))).
Local Notation d0 := (lin3e257_measured.lowD k 3).
Local Notation P0 := (upperP k).
Lemma reg_rootG : lin3e42_fast.RegA P0.
Proof. exact (lin3e42_fast.regA_PL k 1 ltac:(clear - K;lia)). Qed.
Lemma four_rootG : P0 mod 4=0.
Proof. assert (E:P0=(PK k+2)*4) by (unfold upperP,Pnx;clear;lia). rewrite E. apply Nat.Div0.mod_mul. Qed.
Lemma early_at (v j:nat) : 2<=v -> v<=2*DL+5 -> j=lin3e259_index.markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true k v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen k v K L (Lim v U)). Qed.
Theorem root_slotG : lin3i42_link.botOKG (dP d0) (FE,3) rootRow.
Proof.
 destruct (lin3h99_price.tops DL) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen k DL reg_rootG four_rootG
   (early_at (2*DL+1) (S DL) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*DL+2) (S DL) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*DL+3) (S (S DL)) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (lin3h99_nine.word_guard P0 (S (DL+2)) (rfd DL) _ _ reg_rootG four_rootG
   (early_at (2*(DL+2)) (DL+2) ltac:(clear;lia) ltac:(clear;lia) T4)
   (early_at (2*DL+5) (S (DL+2)) ltac:(clear;lia) ltac:(clear;lia) T5) Zr) as G.
 rewrite (lin3h99_nine.two_adv k (2*(DL+2)) (2*DL+5) (DL+2) (rfd DL)).
 destruct G as (_ & G). exact (conj eq_refl G).
Qed.
End RootSlot.
End lin3i43_rslot.

Module lin3xg2_row.
(* one row of the line stack as a fact (rowPass) and its two kinds (cut, tied) *)
(* A row that the stop finds exactly at its deadline has no paid visit. *)
(* One row, tape side.  rowPass: whatever visits the row's caller A allows up to date m, a row standing at index h1 with word (t,R) reaches A at date m,
   and the word it leaves is the ledger word of (u, m, fv).  How the row gets there (cut, tied, ..) does not matter to its users. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain
 lin3e583_pass lin3e583_block lin3e664_prefix lin3e665_align lin3e672_lean lin3e674_lift lin3e675_zero lin3e659_bound lin3f27_link lin3e716_rear
 lin3e716_iter lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn.
Local Notation overV := lin3i36_visit.overV.
Local Notation rapid := lin3e318_three.rapid.
Local Notation routesTo := lin3w09_cut.routesTo.
Definition rowPass (d:ldat) (r:Z) (h1 u m:nat) fv : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\ runsZ (dP d) post T=rowRuns d r u m fv (runsZ (Pnx (dP d)) t R).

(* the row's own clock: which call reaches index h1 of the row above *)
Definition rowGate (d:ldat) (r:Z) (h1:nat) : Prop := RegA (dP d) /\ routesTo d r h1.
(* First kind: a cut row (date u < m). *)
Definition cutFit (d:ldat) (r:Z) (i h1 q m:nat) : Prop := let u:=thirdDate h1+q in
 (q<=3 /\ (forall v,thirdDate h1<=v<u -> rowFund d r v)) /\ (viable d r /\ dlam d=lamT i /\ rapid d /\ linedUp d /\ durable d r u) /\
 u<m /\ (fitsRow d r u (u/2) /\ forced d r u /\ markedFrom d r u).
(* Second kind: a tied row (date = m). It pays no toll. *)
Theorem pass_tie d r h1 q : q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
 rowPass d r h1 (thirdDate h1+q) (thirdDate h1+q) (cutFields d r h1 q).
Proof. intros Hq Fu A R t c V O. exact (lin3xf2_cut.tie_rowK A d r h1 q R t c V Hq Fu O). Qed.
End lin3xg2_row.

Module lin3xt1_lscan.
Import lin3e223_place lin3e41_tow lin3e570_row lin3e257_budget lin3e42_fast lin3e257_measured lin3e9_unit lin3e103_asc lin3e323_land lin3e594_prefix
 lin3e664_solid lin3e669_align lin3e544_head lin3e525_tick lin3e577_tick lin3e8_arith lin3e34_tr lin3e672_lean lin3e15_ucls lin3e9_inv lin3e11_inv
 lin3e530_ledger lin3e259_index lin3e573_order lin3e288_reserve lin3e772_bounds lin3v12_slot.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e642_pay.visits_left
 lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX
 lin3e653_start.horizonY rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg KR AP afterLean behindLean lin3e675_turn.canTurn
 lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
(* The contact visit of an occupied root, route free.  b = the origin flag (true: the line, false: pinch / fold / child), k = the level, both variables.
   Band: retryPrice = low (15 A <= 112 X) or high (8 X + 3 P + 12 <= A, 15 A <= 352 X), X = 4^P, A = chargeAt. *)
Import lin3x08_tick.
Local Notation firstOverL := lin3h68_root.firstOverL.
Definition bandL (b:lin3h15_base.Line) k C :=
 let d:=lowD k 3 in C mod 2=1 /\ lin3e773_lower.retryPrice d (valueAt d (dueL b k 0) C (markerAt 2 C)).
Lemma band_scan b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> bandL b k C ->
 lin3w43_scan.highScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F [Odd Rng].
 destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (lin3h70_root.bottom_ageL b k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact (proj1 (lin3e773_lower.retry_limits d x Reg Rng)).
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(clear - I MC m;lia) ltac:(clear - MC m;lia) ltac:(clear - I MC m;lia) ltac:(clear - I m;lia)) XA). }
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
     split;[exact (Now i ltac:(clear - I m;lia))|].
     exact (bottom_landL b k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_landL b k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. split;[|split;[exact Rng|]].
   + unfold x,d,r. rewrite lin3h70_root.bottom_priceL by lia.
     exact (proj2 (@lin3h15_e504_class.marker_class b k (S C) m ltac:(clear - K;lia) ltac:(clear - MC m;lia)) ltac:(clear - Age MC m;lia)).
   + unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
Theorem band_walk b k C G a z R :
 let P:=upperP k in let m:=markerAt 2 C in
 let v:=(m,sixGap P,Some (hold P G a),@None N) in
 7<=k -> firstOverL b k C -> bandL b k C -> rich P G -> (0<=a)%Z -> (4100<=hold P G a)%N ->
 walks P (dueL b k C) (@lin3h15_e505_step.line b k C v z) R (@lin3h15_e505_step.line b k (S C) (@lin3h15_e505_step.advance b k C v) z) R /\
 intact (lowD k 3) (dueL b k 0) (S C) m.
Proof.
 intros P m v K F Price Rich Pos Hg.
 set (d:=lowD k 3). set (r:=dueL b k 0).
 destruct (band_scan b k C K F Price) as (Scan & LP & RL & New). fold d r m in Scan,LP,RL,New.
 change (dP d) with P in Scan,LP,RL.
 split;[|exact New].
 destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. fold d r in V.
 assert (MC:m<=C) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);pose proof (proj1 Price) as O;
   pose proof (Nat.div_mod C 2 ltac:(lia));lia).
 pose proof (floor_value d r C m V MC) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 change (dP d) with P in Reg,HOG,HKU.
 pose proof (proj1 (lin3e773_lower.retry_limits d _ Reg (proj2 Price))) as XA. fold d r m in XA.
 pose proof (large_any P (valueAt d r C m) G a (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (C0:0<C) by (pose proof (Nat.div_mod C 2 ltac:(lia));pose proof (proj1 Price);lia).
 assert (W1:@lin3h15_e504_class.writes b k C m=saved d r C m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (W2:@lin3h15_e504_class.writes b k (S C) m=saved d r (S C) m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (CX:rowIn d r C=dueL b k C) by (apply lin3h70_root.bottom_cashL;lia).
 assert (XE:lin3e257_gate.outR d (dueL b k C) m=valueAt d r C m) by (rewrite <-CX;reflexivity).
 apply goes_walk. unfold lin3h15_e505_step.line,lin3h15_e505_step.advance,localNext,v,lin3h15_e505_step.frame. cbv zeta.
 fold d. change (dP d) with P. rewrite XE,W1,W2,<-CX,<-RL,<-LP. intro X.
 refine (lin3w43_scan.high_merge d (rowIn d r C) (saved d r C m) (hold P G a) z X Scan Hg _ _);change (dP d) with P;rewrite LP.
 - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   assert (0<=valueAt d r C m)%Z by lia. nia.
 - exact Room.
Qed.
End lin3xt1_lscan.
