(* lin3xs6_z_ex6u_c_x06_w_i41_tenf: lin3ex6u_c_x06_w_i41_tenf WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex6u_c_x06_w_i41_tenf. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e233_mark lin3e233_train lin3e242_fall lin3e249_guard lin3e261_birth lin3e279_rows lin3e281_clear lin3e306_contact lin3e306_descend lin3e306_gap lin3e35_kap lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e532_budget lin3e536_flow lin3e537_cross lin3e560_gap lin3e565_seed lin3e570_lift lin3e570_ready lin3e570_row lin3e572_start lin3e582_path lin3e583_block lin3e583_four lin3e614_seed lin3e619_place lin3e626_direct lin3e626_kind lin3e640_stop lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep lin3ex6u_c_i27_grow lin3ex6u_c_i33_ten lin3ex6u_c_i41_tenf lin3ex6u_c_x06_w_i27_life lin3ex6u_c_x06_w_i32_exit lin3xs6_z_ex6u_c_x06_w_i32_exit lin3ex6u_c_x06_w_i32_kind lin3ex6u_c_x06_w_i33_ten lin3f07_parent lin3f83_class lin3h12_route lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h30_ladder lin3h52_chain lin3h53_stack lin3h61_kind lin3h62_rows lin3i25_band lin3i25_sizes lin3i27_grow lin3i32_exit lin3i32_tok lin3i33_ten lin3i41_tenf lin3r_rules lin3x03_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3h12_route lin3e560_gap lin3e582_path lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3e42_fast lin3h30_ladder lin3e537_cross lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h17_e546_gate lin3h22_values lin3e227_upper.
From L3 Require Import lin3e42_fast.
From L3 Require Import lin3e583_four lin3e583_block lin3e570_row lin3e570_lift lin3e570_ready lin3e565_seed.
From L3 Require Import lin3h53_stack lin3i25_sizes lin3i25_band.
From L3 Require Import lin3i27_grow lin3e572_start lin3i32_tok.
From L3 Require Import lin3i32_exit.
From L3 Require Import lin3i33_ten lin3i41_tenf.
From L3 Require Import lin3ex6u_c_x06_w_i41_tenf.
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
Local Open Scope nat_scope.
Local Notation routePaid := lin3e583_block.routePaid.
Local Open Scope nat_scope.
Local Notation matureLine := lin3x03_pay.anyLevel.
Section TenF.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrTenF := (lin3i41_tenf.irrTenF n d2 dsc).
Local Notation ten_forget := (lin3i41_tenf.ten_forget n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_tenF FbN m kd e1 Wf Uf Kf (mid:Q*tape) :
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (6*4^(S m)-3) (7*4^(S m)) -> lin3ex6u_c_i33_ten.towerTen n d2 dsc m 10 Wf Uf Kf ->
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
 destruct (lin3ex6u_c_i33_ten.kind_three dsc _ _ _ _ _ KC) as (K3 & Ht & Hp & Hq).
 destruct (lin3ex6u_c_i41_tenf.ten_blockF f Wf (childClock (dsc m) (bT m)) Uf Kf Rf HUf HKf v pk w true 0 0 RC ltac:(lia) ltac:(lia) PB E3)
   as (w' & Act & AT & VF).
 pose proof (lin3ex6u_c_i33_ten.ten_linked n d2 dsc m 10 Wf Uf Kf T (S m) 0 eq_refl) as Lk. fold f g in Lk.
 pose proof (lin3ex6u_c_i33_ten.ten_bottom n d2 dsc m 10 Wf Uf Kf T EP2) as Bot. fold f in Bot.
 pose proof (lin3ex6u_c_i33_ten.ten_clock n d2 dsc m 10 Wf Uf Kf T) as Clk. fold f g in Clk.
 set (l:=rU 0 (S m)) in *.
 assert (Cn:forall q, cnt l q=4^(S m)*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos (S m)) as Pq. remember (4^(S m)) as Q4 eqn:Eq4.
 pose proof (botU_moved l 0 3) as BU. change (0+3) with 3 in BU.
 destruct (lin3ex6u_c_x06_w_i32_kind.irr_stackK n d2 W U K FbN _ _ (moved l 3) (dP f) g 3 (6*Q4-3) 7 z y0 _ _ true 0 0 mid
   ltac:(rewrite cnt_moved,Cn;replace (Q4*7) with (7*Q4) by lia;exact L) Rd O St
   (linked_moved l (dP f) g 0 3 7 Lk)
   ltac:(rewrite botP_moved;exact Bot)
   ltac:(intros i Hi;rewrite cnt_moved,Cn in Hi;rewrite botF_moved,BU,Cn;
         replace (botU l 0+Q4*3+i) with (botU l 0+(Q4*3+i)) by lia;rewrite Clk by lia;f_equal;lia)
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
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (8*4^m-3) (44*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> lin3ex6u_c_i33_ten.towerTen n d2 dsc m 10 Wf Uf Kf ->
 RegA (rowP C (S (S (S m)))) ->
 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrFailed n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->+ dst /\ irrTenF FbN m kd e1 dst.
Proof.
 intros L T TT RC He1 He2 F.
 pose proof (Nat.pow_succ_r' 4 m) as E4. pose proof (pow4_pos m) as Pm.
 assert (E8:8<=rowP C (S (S m))) by (change (rowP C (S (S m))) with (Pnx (rowP C (S m)));unfold Pnx;lia).
 destruct (lin3ex6u_c_x06_w_i33_ten.irr_born n d2 W U K dsc FbN m kd e1 mid (lin3ex6u_c_x06_w_i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (8*4^m-3) (4*4^m) ltac:(lia) ltac:(lia) L) T ltac:(lia) F)
   as (c1 & Run1 & F1).
 destruct (lin3ex6u_c_x06_w_i33_ten.irr_armed n d2 W U K dsc FbN m kd e1 Wf Uf Kf c1 (lin3ex6u_c_x06_w_i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (3*4^(S m)-3) (2*4^(S m)) ltac:(lia) ltac:(lia) L) TT He1 He2 F1)
   as (c2 & Run2 & F2).
 destruct (lin3ex6u_c_x06_w_i33_ten.irr_over n d2 W U K dsc FbN m kd e1 Wf Uf Kf c2 (lin3ex6u_c_x06_w_i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (5*4^(S m)-3) (4^(S m)) ltac:(lia) ltac:(lia) L) TT He1 He2 F2)
   as (c3 & Run3 & F3).
 destruct (irr_tenF FbN m kd e1 Wf Uf Kf c3 (lin3ex6u_c_x06_w_i33_ten.line_less n d2 W U K (8*4^m-3) (44*4^m) (6*4^(S m)-3) (7*4^(S m)) ltac:(lia) ltac:(lia) L) TT RC ltac:(lia) He2 F3)
   as (c4 & Run4 & F4).
 exists c4. split;[|exact F4].
 apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 Run2)).
 exact (progress_evstep_trans _ _ _ _ Run3 Run4).
Qed.
Theorem irr_grown_tenF FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st Wf Uf Kf :
 let M:=ka-6 in let f:=farX e C (ka-4) in let e1:=2+v+f in
 m0<=M ->
 (forall j, m0<=j<M -> lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ lin3ex6u_c_i27_grow.towerOK n d2 dsc j) ->
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^M-3) (49*4^M) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc M -> lin3ex6u_c_i33_ten.towerTen n d2 dsc M 10 Wf Uf Kf ->
 ka<=5*P0K ka ->
 creditAt res e fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> scales5 f v ->
 lin3xs6_z_e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 RegA (rowP C (S (S (S M)))) -> 2*rowP C (S (S M))+9<=e1 -> e1+5<=rowP C (S (S (S M))) ->
 irrGrown n d2 dsc FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ irrTenF FbN M kd e1 dst.
Proof.
 intros M f e1 HM H L TM TT HP Cr Band Top K5 Mg Kn GO RC He1 He2 G.
 pose proof (pow4_pos M) as Pm.
 destruct (lin3xs6_z_ex6u_c_x06_w_i32_exit.irr_to_fail n d2 W U K dsc FbN res fc m0 y mid v r0 X kd hd bb st HM H
   (lin3ex6u_c_x06_w_i33_ten.line_less n d2 W U K (3*4^M-3) (49*4^M) (3*4^M-3) (5*4^M) ltac:(lia) ltac:(lia) L) TM HP Cr Band Top K5 Mg Kn GO G)
   as (c1 & Run1 & F1).
 destruct (irr_fail_tenF FbN M kd e1 Wf Uf Kf c1
   (lin3ex6u_c_x06_w_i33_ten.line_less n d2 W U K (3*4^M-3) (49*4^M) (8*4^M-3) (44*4^M) ltac:(lia) ltac:(lia) L) TM TT RC He1 He2 F1)
   as (c2 & Run2 & F2).
 exists c2. split;[|exact F2]. exact (progress_trans _ _ _ _ Run1 Run2).
Qed.
End TenF.
