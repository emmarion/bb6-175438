(* lin3yb7_w_xz0_mid (stage lin3xz0): THE SPENT ROW ON THE LINE AT ANY PRICE UP TO AP, at every table index.
   middle_good : a windowed price in the middle band (112 X < 15 A, A < 8 X + 3 P + 12) has a good start 8 X - A.  lin3e774_third.third_good and lin3e786_good.second_good prove this at the top two decks only; the window
                 lin3xw4_res.row_windowed holds at every row, so the condition i <= 1 of lin3xt3_lrows.dueKind was a bound of the proof.
   due_low     : one row given by its rectangle, date 2 mod 4, 15 A <= 352 X: lin3yb7_w_xy1_cone.due_kind at any index.
   spent_law   : u < D, price at most AP, slot 1, not row_edge -> rowLaw n m b false i.  spent_lawC : a row in row_high2 or row_mid2, not in row_edge, with the carry flag of lin3yb7_w_xy2_kind.carryL: neither is a gap.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb1_carry lin3yb7_w_yb1_bare lin3yb1_crows lin3x71_child lin3x34_cap lin3x34_four lin3x17_hit lin3e534_size lin3e582_route lin3e575_gate lin3e769_ready lin3e229_hit lin3h32_line lin3h30_ladder lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3ya8_z_xt3_lfree lin3ya8_z_xt0_line lin3exv_edge.
From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require lin3yb7_w_xy1_cone lin3yb7_w_xy2_lean lin3yb7_w_xy2_kind lin3xu2_seed lin3e774_clock lin3e775_seed lin3yb7_w_yb1_kindA lin3yb7_w_xz0_high lin3xu0_row lin3w11_mass lin3yb1_paid.
From L3 Require Import lin3xy2_tape lin3yb7_w_xy2_rows.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation rowGap := lin3yb1_kind.rowGap.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation scale := lin3e774_residue.scale.
Theorem middle_good P h y : lin3xu2_seed.windowed P h y -> lin3e774_residue.middle P y -> lin3e774_land.good P h (lin3e774_residue.startT P y).
Proof.
 intros W Mi. pose proof (proj1 (proj1 W)) as Size. destruct (lin3e774_residue.scale_div (S (S h)) P ltac:(lia)) as (v & V).
 assert (Rs:lin3xu2_seed.reseed P h y (lin3e774_residue.startT P y)) by (exists (-16*v)%Z;unfold lin3e774_residue.startT,lin3e775_seed.lowStart;rewrite V;ring).
 destruct (lin3xu2_seed.window_seed P h y _ W Rs) as (D & G). apply G. destruct Mi as (Lo & Hi).
 assert (A:lin3e774_clock.clock P (lin3e774_residue.startT P y) 0 P (lin3e774_residue.startT P y)) by (apply lin3e774_clock.first_clock;unfold lin3e774_residue.startT;lia).
 destruct (Z_le_gt_dec 0 (lin3e774_residue.startT P y)) as [X|X];[exact X|exfalso].
 pose proof (lin3e774_clock.far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)) as Fe. unfold lin3e774_residue.startT,lin3e774_residue.marginSize in *. lia.
Qed.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : S i<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Mp : (0<W)%Z.
Hypothesis Q : q=1.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Hypothesis V8 : (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z.
Hypothesis Eg : u+2<D0.
Hypothesis Fh : dh d=dh (lin3xu0_row.rD ka i).
Hypothesis Fc : dc d=dc (lin3xu0_row.rD ka i).
Hypothesis I4 : i+4<=ka.
Hypothesis Cap : (rowPrice d r u<=AP (dP d))%Z.
Hypothesis Lo : (15*chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d))%Z.
Theorem due_low : rowEnd d r h (S u) pm (lin3xt3_lcut.dueOf d r u) /\ keepRow d r (S u) pm /\ linkC false d r (S u) D0 D0 (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r (S u) D0 (S D0) (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q)).
Proof.
 assert (K7:7<=ka) by (clear - K;lia). pose proof (lin3yb7_w_xy1_cone.Age n i d h q Dh Big) as Ag. pose proof (lin3yb7_w_xy1_cone.Bg n i h q Big) as Bg.
 assert (Lt1:S u<pm) by (clear - Eg Pm;lia). destruct (lin3yb7_w_xy1_cone.Next n i d W xs h q K El Ek Ep R Bw Mp V8) as (Tl & Fi).
 pose proof (lin3yb7_w_xy2_lean.wind n i d W xs h q K I4 El Ep R Co Dh Big Fh Fc) as Wd.
 assert (Tc:(rowPrice d r u<tollL (dP d))%Z).
 { pose proof (proj1 (lin3yb7_w_xy2_lean.RA d W xs h q R)) as Rz. pose proof (lin3h78_wide.toll_form _ Rz) as T. destruct (lin3yb7_w_xy2_lean.sizes d W xs h q R) as (A & B & _). pose proof Cap as C. clear - A B C T. lia. }
 assert (Du:lin3xt3_lrows.dueKind 0 d r u q) by (left;split;[exact Q|split;[exact Lo|split;[exact Cap|split;[exact Tc|left;clear;lia]]]]).
 assert (Gd:q=1 -> lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) by (intros _;exact (middle_good _ _ _ Wd)).
 pose proof (lin3yb7_w_xy1_one.one_due ka (S i) d W xs h q pm (dP d) (lin3e570_row.rowIn d r) 0 _ K7 (lin3yb7_w_xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Ag Bg Lt1 Du Gd Tl Fi eq_refl (fun v _=>eq_refl)) as O1.
 pose proof (lin3yb1_again.keep_one _ _ _ _ _ _ _ _ _ O1) as Kp.
 assert (F0:forall mg fr,(1<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d r (S u) D0 (lin3xt3_lcut.dueOf d r u) (fr,3) (lin3xt3_lcut.dueFront q,3)).
 { intros mg fr Mg. pose proof (lin3yb7_w_xy1_one.due_free ka (S i) d W xs h q (D0-1) 0 mg fr _ K7 (lin3yb7_w_xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Ag Bg ltac:(clear - Eg;lia) Du Tl Fi Zero (conj Mg (Z.le_refl _))) as F.
   replace (S (D0-1)) with D0 in F by (clear - Eg;lia). exact F. }
 split;[exact (lin3ya3_rows.end_one d r h (S u) pm _ O1)|]. split;[exact Kp|]. split;[intros mg fr Mg _ _;left;exact (F0 mg fr Mg)|].
 intros Sv mg fr Mg Nf Wn. destruct Sv as [Sv|Sp].
 - left. exact (lin3yb7_w_xy1_one.due_free ka (S i) d W xs h q D0 0 mg fr _ K7 (lin3yb7_w_xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Ag Bg ltac:(clear - Eg;lia) Du Tl Fi Sv (conj Mg (Z.le_refl _))).
 - right;right. exact (lin3yb7_w_xy1_cone.free_more n i d W xs h q D0 pm K I El Ek Ep R Ra Big Pm Eg _ _ mg fr Mg (F0 mg fr Mg) Wn Kp Sp (Nf eq_refl)).
Qed.
End One.
(* THE ROW LAW: slot 1, any price up to AP, any row *)
Theorem spent_law n m b i : lU (level n) m i<lM (level n) m i -> (lP (level n) i (lU (level n) m i)<=AP (lSz (level n) i))%Z -> sl (lU (level n) m i)=1 -> ~lin3yb1_kind.row_edge (level n) m i ->
 lin3yb7_w_yb1_kindA.rowLaw n m b false i.
Proof.
 intros Lt Cap Sl Ne. set (ka:=level n) in *.
 destruct (Z_le_gt_dec (15*chargeAt (lSz ka i) (lP ka i (lU ka m i))) (352*4^Z.of_nat (lSz ka i))) as [Lo|Hi];[|exact (lin3yb7_w_xz0_high.high_law n m b i (conj Lt (conj Cap (conj Sl (Z.gt_lt _ _ Hi)))) Ne)].
 intros d W xs pm F. fold ka in F |- *. set (u:=lU ka m i) in *. set (D:=lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & Dk).
 assert (Fh:dh d=dh (lin3xu0_row.rD ka i)) by tauto. assert (Fc:dc d=dc (lin3xu0_row.rD ka i)) by tauto. clear Dk.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (thirdLength u)+sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Eg:u+2<D) by (destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply Ne;exact (conj Lt (conj Cap E))|exact E]).
 assert (Mp0:(0<W)%Z) by (pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia));lia).
 assert (Pr:rowPrice d (xs 0) u=lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lSz ka i) by exact Ep.
 assert (V8:(4^Z.of_nat (dP d)<=8*rowPrice d (xs 0%nat) u)%Z).
 { rewrite Pr,Sz. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m i))) as [E|E];[fold u in E;lia|]. exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil ka i) _ (lin3w11_rows.size_ge ka i ltac:(clear - K;lia)) eq_refl E). }
 pose proof (due_low n i d W xs (thirdLength u) (sl u) D pm K ltac:(lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Sl BigT Zero) as G. rewrite Eu' in G.
 destruct (G Pm V8 Eg Fh Fc I ltac:(rewrite Pr,Sz;exact Cap) ltac:(rewrite Pr,Sz;exact Lo)) as (A & B & C & E).
 exists (S u),(lin3xt3_lcut.dueOf d (xs 0) u),(@None (list lin3b2_rle.run->list lin3b2_rle.run)),(fun _:lin3f27_link.front=>lin3xt3_lcut.dueFront (sl u)).
 split;[exact (end_plain _ _ _ _ _ _ A)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|discriminate].
Qed.
Theorem spent_lawC n m b i : lin3yb1_kind.row_high2 (level n) m i \/ lin3yb1_kind.row_mid2 (level n) m i -> ~lin3yb1_kind.row_edge (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xy2_kind.carryL (level n) m i) i.
Proof.
 intros H E. assert (A:lU (level n) m i<lM (level n) m i /\ (lP (level n) i (lU (level n) m i)<=AP (lSz (level n) i))%Z /\ sl (lU (level n) m i)=1) by (destruct H as [(A & B & C & _)|(A & B & C & _)];exact (conj A (conj B C))).
 destruct A as (A & B & C). assert (F:lin3yb7_w_xy2_kind.carryL (level n) m i=false) by (unfold lin3yb7_w_xy2_kind.carryL,lin3yb7_w_yb1_ckind.carryN;rewrite C;cbn [Nat.eqb];rewrite andb_false_r;reflexivity).
 rewrite F. exact (spent_law n m b i A B C E).
Qed.
