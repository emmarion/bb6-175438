(* 22 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e267_to_e581_range e272_to_h69_last e27_to_e38_up e305_to_e311_small e30_to_e40_chk e318_to_e675_turn e343_to_e695_law
 e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join
 e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e534_to_e575_words e565_to_exv_law e570_to_e617_path e575_gate_to_gate e645_to_x17_dig
 e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap e725_space_to_space
 e732_to_v12_mid e734_to_x03_tape e736_to_x05_slot e766_to_xt2_walk e774_to_xf2_cut e774_to_xu8_good e774_to_xy4_slot2 e775_law_to_law
 e775_to_xu2_fall e786_to_v10_fold ex1_to_ya1_cond ex6u_to_i31_tower ex6u_to_xb1_scan ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg
 ex6u_to_xy2_mid exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows f56_to_xe5_cut h20_to_h30_restart h32_to_x21_row
 h68_to_x12_v_i40_rows i03_to_zf0_contact i12_to_w12_guards i42_to_xy3_slot v18_to_xf4_cut v20_to_xt6_lnum x06_to_xy2_step x11_to_xt2_root
 x12_to_yb7_date x28_to_ya7_exit xd0_to_zg_restnum xf1_to_xz3_deep xf3_to_yb1_edge1 xf4_to_xz5_price xs7_to_xw4_visit xt6_to_yb3_reg xv4_to_ya4_high0
 xv7_to_ya6_class xw5_to_ya5_stops xw5_to_yb1_own xx7_to_xy4_slot4 xx9_to_yb1_stepM xy1_to_yb1_tied xy4_to_xz4_num xy9_clock_to_clock xz0_to_xz7_band
 xz0_to_ze2_plain xz1_saved_to_strip xz1_to_xz1_band xz1_to_xz1_near xz1_to_xz4_law xz3_adic_to_inst yb1_kindT_to_rowsN.
From L3 Require lin3xy9_far lin3xz0_low lin3xz5_up.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation raiseM := lin3yb1_tied.raiseM.
Local Notation lCeil := lin3yb1_date.lCeil.

Module lin3xz0_mid.
(* The spent row on the line at any price up to AP, at every table index.
   middle_good : a windowed price in the middle band (112 X < 15 A, A < 8 X + 3 P + 12) has a good start 8 X - A. The window lin3xw4_res.row_windowed
   holds at every row.
   due_law : slots 0, 1, 2, price at most AP, slot 1 with 15 A <= 352 X, at lin3zg_frame.farTwo. spent_law : u < D, price at most AP, slot 1, farTwo ->
   rowLaw n m b false i. spent_lawC : a row in row_high2 or row_mid2, not in row_edge, with the carry flag of lin3xy2_kind.carryL. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap lin3xy2_tape
 lin3xy2_rows.
Local Open Scope nat_scope.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation AP := lin3e9_unit.AP.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Theorem middle_good P h y : lin3xu2_seed.windowed P h y -> lin3e774_residue.middle P y -> lin3e774_land.good P h (lin3e774_residue.startT P y).
Proof.
 intros W Mi. pose proof (proj1 (proj1 W)) as Size. destruct (lin3e774_residue.scale_div (S (S h)) P ltac:(lia)) as (v & V).
 assert (Rs:lin3xu2_seed.reseed P h y (lin3e774_residue.startT P y)) by (exists (-16*v)%Z;unfold lin3e774_residue.startT,lin3e775_seed.lowStart;rewrite V;ring).
 destruct (lin3xu2_seed.window_seed P h y _ W Rs) as (D & G). apply G. destruct Mi as (Lo & Hi).
 assert (A:lin3e774_clock.clock P (lin3e774_residue.startT P y) 0 P (lin3e774_residue.startT P y)) by (apply lin3e774_clock.first_clock;unfold lin3e774_residue.startT;lia).
 destruct (Z_le_gt_dec 0 (lin3e774_residue.startT P y)) as [X|X];[exact X|exfalso].
 pose proof (lin3e774_clock.far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)) as Fe. unfold lin3e774_residue.startT,lin3e774_residue.marginSize in *. lia.
Qed.
(* The row law: slots 0, 1, 2, unpaid, slot 1 up to 352/15 X, any row *)
Theorem due_law n m b i : lU (level n) m i<lM (level n) m i -> (lP (level n) i (lU (level n) m i)<=AP (lSz (level n) i))%Z -> sl (lU (level n) m i)<>3 ->
 (sl (lU (level n) m i)=1 -> (15*chargeAt (lSz (level n) i) (lP (level n) i (lU (level n) m i))<=352*4^Z.of_nat (lSz (level n) i))%Z) -> lin3zg_frame.farTwo (level n) m i -> lin3yb1_kindA.rowLaw n m b false i.
Proof.
 intros Lt Cap Sl Lo Far d W xs pm F. pose proof (lin3zg_frame.row_frame _ _ _ _ _ _ _ F Far) as Fr. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F,Fr. fold ka u D in F,Fr.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & _).
 destruct Fr as ((Upm & Eg) & Mp0 & (Q & Eu' & BigT) & (Pr & Sz) & V8 & Wd & Lw).
 specialize (Lw Cap). rewrite <-Pr,<-Sz in Cap,Lo.
 assert (Du:lin3xt3_lrows.dueKind 0 d (xs 0) u (sl u)) by (destruct (Nat.eq_dec (sl u) 1) as [X|X];[left;split;[exact X|split;[exact (Lo X)|split;[exact Cap|split;[exact Lw|left;clear;lia]]]]|right;split;[clear - Q Sl X;lia|exact Cap]]).
 pose proof (lin3xy1_cone.due_kind n i d W xs (thirdLength u) (sl u) D pm K ltac:(clear - I;lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 BigT Zero) as G. rewrite Eu' in G.
 destruct (G Upm Pm V8 Eg 0 Du (fun _=>middle_good _ _ _ Wd)) as (A & B & C & E).
 exists (S u),(lin3xt3_lcut.dueOf d (xs 0) u),(@None (list lin3b2_rle.run->list lin3b2_rle.run)),(fun _:lin3f27_link.front=>lin3xt3_lcut.dueFront (sl u)).
 split;[exact (end_plain _ _ _ _ _ _ A)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|discriminate].
Qed.
(* The row law: slot 1, any price up to AP, any row *)
Theorem spent_law n m b i : lU (level n) m i<lM (level n) m i -> (lP (level n) i (lU (level n) m i)<=AP (lSz (level n) i))%Z -> sl (lU (level n) m i)=1 -> lin3zg_frame.farTwo (level n) m i ->
 lin3yb1_kindA.rowLaw n m b false i.
Proof.
 intros Lt Cap Sl Far. destruct (Z_le_gt_dec (15*chargeAt (lSz (level n) i) (lP (level n) i (lU (level n) m i))) (352*4^Z.of_nat (lSz (level n) i))) as [Lo|Hi].
 - exact (due_law n m b i Lt Cap ltac:(rewrite Sl;discriminate) (fun _=>Lo) Far).
 - exact (lin3xz0_high.high_law n m b i (conj Lt (conj Cap (conj Sl (Z.gt_lt _ _ Hi)))) Far).
Qed.
Theorem spent_lawC n m b i : lin3yb1_kind.row_high2 (level n) m i \/ lin3yb1_kind.row_mid2 (level n) m i -> ~lin3yb1_kind.row_edge (level n) m i -> lin3yb1_kindA.rowLaw n m b (lin3xy2_kind.carryL (level n) m i) i.
Proof.
 intros H E. assert (A:lU (level n) m i<lM (level n) m i /\ (lP (level n) i (lU (level n) m i)<=AP (lSz (level n) i))%Z /\ sl (lU (level n) m i)=1) by (destruct H as [(A & B & C & _)|(A & B & C & _)];exact (conj A (conj B C))).
 destruct A as (A & B & C). assert (F:lin3xy2_kind.carryL (level n) m i=false) by (unfold lin3xy2_kind.carryL,lin3yb1_ckind.carryN;rewrite C;cbn [Nat.eqb];rewrite andb_false_r;reflexivity).
 rewrite F. exact (spent_law n m b i A B C (lin3zg_frame.edge_far _ _ _ A B E)).
Qed.
End lin3xz0_mid.

Module lin3xz0_carry.
(* The carrying row on the line up to 5.5 X, at every table index, as a row law of lin3yb1_kindA with the carry flag true.
   carry_law : row_carry (date 0 mod 4, unpaid), price at most 5.5 X, farTwo -> rowLaw n m b true i. carry_on : the flag lin3xy2_kind.carryL is true at
   such a row. The good start 8 X - A is lin3xz0_mid.middle_good; the word above is ready by edge_ready (the row's own window with
   lin3xx7_slot.all_edge). *)
(* the word above is ready up to 23/8, from the row's own rectangle *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap lin3xy2_tape
 lin3xy2_rows lin3xz0_mid.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation FE := lin3f27_link.FE.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Theorem edge_ready d W xs U H0 h b c x : lin3x17_row.rowRect d W xs U H0 -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
 (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Proof.
 intros R Mb Mc Y0 Y1. destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) (10+4*h) (5+2*h) b c x ltac:(lia) Mb Mc Y0) as (a & j & t & Wn).
 apply (lin3xx7_slot.all_edge _ a j t _ Y0);[|exact Wn]. pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat (2*S (dP d)+2)) ltac:(lia) ltac:(lia)) as X2. change (4^2)%Z with 16%Z in X2. lia.
Qed.
Theorem carry_law n m b i : lin3yb1_kind.row_carry (level n) m i -> (2*lP (level n) i (lU (level n) m i)<=11*4^Z.of_nat (lSz (level n) i))%Z -> lin3zg_frame.farTwo (level n) m i ->
 lin3yb1_kindA.rowLaw n m b true i.
Proof.
 intros (Lt & Cap & Sl) C11 Far d W xs pm F. pose proof (lin3zg_frame.row_frame _ _ _ _ _ _ _ F Far) as Fr. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F,Fr. fold ka u D in F,Fr.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & _).
 destruct Fr as ((Upm & Eg) & Mp0 & (Q & Eu' & BigT) & (Pr & Sz) & V8 & Wd & Lw).
 specialize (Lw Cap). rewrite <-Pr,<-Sz in Cap,C11.
 pose proof (lin3xy1_cone.carry_kind n i d W xs (thirdLength u) (sl u) D pm K ltac:(clear - I;lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Q BigT Zero) as G. rewrite Eu' in G.
 destruct (G Upm Pm V8 Eg Lw Sl Cap C11 (middle_good _ _ _ Wd) (or_intror (fun b0 c0=>edge_ready d W xs _ _ (thirdLength u) b0 c0 _ R))) as (A & B & C & E).
 exists (S u),(lin3yb1_carry.bareOf d (xs 0) u (thirdLength u)),(@None (list lin3b2_rle.run->list lin3b2_rle.run)),(fun _:lin3f27_link.front=>FE).
 split;[exact (conj A eq_refl)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|intros _ fr;discriminate].
Qed.
Lemma carry_on k m i : 7<=k -> lin3yb1_kind.row_carry k m i -> lin3xy2_kind.carryL k m i=true.
Proof.
 intros K (Lt & Cap & Sl). pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Af. pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Tf.
 pose proof (lin3w11_rows.size_pow _ (proj1 (lin3e38_lvl.regPL k (S (S i)) ltac:(lia)))) as Sp. change (PL k (S (S i))) with (lSz k i) in Af,Tf,Sp.
 unfold lin3xy2_kind.carryL,lin3xy2_kind.missN,lin3yb1_ckind.carryN,lin3yb1_ckind.tieN,lin3yb1_ckind.paidN. rewrite Sl,(proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Lt)).
 assert (Lt2:(lP k i (lU k m i)<tollL (lSz k i))%Z) by (clear - Cap Af Tf Sp;lia). rewrite (proj2 (Z.leb_gt _ _) Lt2),(proj2 (Z.ltb_ge _ _) Cap). reflexivity.
Qed.
(* What it owes to the row above *)
Local Notation next_mark := lin3yb1_ckind.next_mark.
Local Notation markR := lin3yb1_kindA.markR.
Section Kind.
Variables (n m c:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Hypothesis K : 9<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3xy1_kind.Two n m c K Lim Tp NT CM.
Let Rect := lin3xy1_kind.Rect n m c K Lf Lim Tp NT CM.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
(* marker 0 of row j+3 at its deadline when row j+2 has slot 3 and a price up to AP *)
Lemma mark_gen j d r W : j<=M -> sl (U j)=3 -> (lP ka j (U j)<=AP (lSz ka j))%Z -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT ka (S j) -> dP d=PL ka (S (S j)) -> lin3e27_geo.vL (lamT (S j)) (kapT ka (S j)) r=W -> (16336*W=lin3w11_mass.massR ka j)%Z ->
 markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11 Dv El Ek Ep B Ma. pose proof (low j ltac:(lia)) as L49.
 destruct (lin3yb1_date.split_date (U j) ltac:(lia)) as (Eu & _). rewrite Q3 in Eu.
 destruct (lin3xg2_rows.coords n j) as (El' & Ek' & Ep'). change (D (S j)) with (thirdLength (U j)). rewrite (lin3i27_grow.baseT_low n d2 ds j).
 assert (E4:U j=4*(thirdLength (U j)+3)) by (unfold thirdDate in Eu;lia). set (t:=thirdLength (U j)+3) in *. replace (thirdLength (U j)) with (t-3) by (unfold t;lia).
 refine (next_mark ka j d r W (ds j) (xs j 0) _ t K7 Dv El Ek Ep B Ma (proj1 (Rect j J)) El' Ek' Ep' (lin3xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) _).
 rewrite (lin3yb1_rect.value_is ka j d r (4*t) (2*t) W Dv El Ek B Ma ltac:(lia)),Ep. unfold lin3yb1_date.lP in C11. rewrite E4 in C11. replace (4*t/2) with (2*t) in C11 by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
 change (PL ka (S (S j))) with (lSz ka j). pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL ka (S (S j)) ltac:(clear - K7;lia))) as Af. change (PL ka (S (S j))) with (lSz ka j) in Af. pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz ka j)) ltac:(clear;lia)). lia.
Qed.
Lemma mark_row j : j<=M -> sl (U j)=3 -> (lP ka j (U j)<=AP (lSz ka j))%Z -> markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11. destruct j as [|i].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). exact (mark_gen 0 d2 amK _ J Q3 C11 (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7)).
 - destruct (lin3xg2_rows.coords n i) as (El & Ek & Ep).
   exact (mark_gen (S i) (ds i) (xs i 0) _ J Q3 C11 (proj1 (Rect i ltac:(lia))) El Ek Ep (lin3xy1_kind.base_row n m c K Lf Lim Tp NT CM i ltac:(lia)) (lin3xg2_rows.row_mass n K i)).
Qed.
End Kind.
End lin3xz0_carry.

Module lin3xy9_edge.
(* The row whose deadline is two dates after its own (lM = lU + 2, row three and up), as lin3yb1_kindA.rowLaw, at every price.
   lean_any2 : lin3xy2_kind.lean_any (a missed row, rear Some) asking only room for one more visit, S u < pm. restAt : what stays of rowRest without its
   clause about the date. two_law : the row law with the carry flag carryL, off restAt and carry_top (and off goneAt when the row is visited once more).
   Spent rows go by lin3xz0_high.high_kind and lin3xz0_mid.middle_good. Row two is not here (its pass ends at m = D - 1): it is never that near, by
   lin3xy9_far.two_far. *)
(* What is left of the missed rows: rowRest without its clause about the date and without the row below. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap lin3b2_rle
 lin3xy2_tape lin3xy2_rows lin3xy2_step lin3yb1_kindA.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation lX := lin3yb1_date.lX.
Local Notation carry_top := lin3yb1_ckind.carry_top.
Local Notation paidN := lin3yb1_ckind.paidN.
Local Notation tieN := lin3yb1_ckind.tieN.
Local Notation carryN := lin3yb1_ckind.carryN.
Local Notation wordN := lin3yb1_ckind.wordN.
Local Notation front := lin3f27_link.front.
Local Notation missN := lin3xy2_kind.missN.
Local Notation carryL := lin3xy2_kind.carryL.
Local Notation goneAt := lin3yb1_kind9.goneAt.
Local Notation rest_strip := lin3xy2_kind.rest_strip.
Local Notation miss_true := lin3xy2_kind.miss_true.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition restAt (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i /\ ((1066*4^Z.of_nat (lSz k i)<100*lP k i (lU k m i))%Z \/
 lU k m i mod 2=0 /\ (100*lP k i (lU k m i)<867*4^Z.of_nat (lSz k i))%Z /\ rest_strip k m i).
Section Lean.
Variables (n m i:nat) (d:ldat) (W:Z) (xs:nat->Z) (pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (lU (level n) m i).
Local Notation D := (lM (level n) m i).
Local Notation h := (thirdLength (lU (level n) m i)).
Local Notation q := (sl (lU (level n) m i)).
Hypothesis K : 9<=ka.
Hypothesis I : i+4<=ka.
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
Hypothesis Ma : (16336*W=lin3w11_mass.massR ka i)%Z.
Hypothesis U9 : 9<=u.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D<=S pm.
Hypothesis Fh : dh d=dh (lin3xu0_row.rD ka i).
Hypothesis Fc : dc d=dc (lin3xu0_row.rD ka i).
Hypothesis Ms : missN ka m i=true.
Hypothesis NR : ~restAt ka m i.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma val w a : a<=w -> valueAt d r w a=lX ka i w a. Proof. exact (lin3yb1_rect.value_is ka i d r w a W (proj1 R) El Ek Bw Ma). Qed.
Theorem lean_any2 : exists o fo,forall v,endM d r h u pm v (Some o) /\ keepM d r u pm (Some o) /\ linkM false d r u D D v (Some o) (fun _=>fo) /\
 (((valueAt d r D 0<=AP (dP d))%Z \/ spentMark d r D) -> (u mod 2=0 -> (100*lP ka i u<867*4^Z.of_nat (lSz ka i))%Z -> (lX ka i D 0<=AP (lSz ka i))%Z) -> linkM true d r u D (S D) v (Some o) (fun _=>fo)).
Proof.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). destruct (miss_true _ _ _ Ms) as (Lt & Ab & Bt).
 assert (Pr:rowPrice d r u=lP ka i u) by (change (valueAt d r u (u/2)=lP ka i u);apply val;apply Nat.Div0.div_le_upper_bound;lia).
 assert (Sz:dP d=lSz ka i) by exact Ep.
 assert (Tp:(100*lP ka i u<=1066*4^Z.of_nat (lSz ka i))%Z).
 { destruct (Z_le_gt_dec (100*lP ka i u) (1066*4^Z.of_nat (lSz ka i))) as [E|E];[exact E|exfalso;apply NR]. split;[exact (conj Lt (conj Ab Bt))|left;lia]. }
 assert (Eu':thirdDate h+q=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Upm':S u<pm) by exact Upm. assert (Ab':(AP (dP d)<rowPrice d r u)%Z) by (rewrite Pr,Sz;exact Ab). assert (Tp':(100*rowPrice d r u<=1066*4^Z.of_nat (dP d))%Z) by (rewrite Pr,Sz;exact Tp).
 pose proof (lin3xy2_lean.lean_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KL.
 pose proof (lin3xy2_lean.strip_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KS.
 pose proof (lin3xy2_lean.train_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KT.
 rewrite Eu' in KL,KS,KT. specialize (KL Upm' Pm Ab' Tp'). specialize (KS Upm' Pm Ab' Tp' Fh Fc). specialize (KT Upm' Pm Ab' Tp' Fh Fc).
 assert (Dc:(u mod 2=0 /\ (100*lP ka i u<867*4^Z.of_nat (lSz ka i))%Z) \/ (u mod 2=0 -> (867*4^Z.of_nat (dP d)<=100*rowPrice d r u)%Z)).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|E];[|right;intro;contradiction]. rewrite Pr,Sz. destruct (Z_lt_ge_dec (100*lP ka i u) (867*4^Z.of_nat (lSz ka i))) as [L|L];[left;exact (conj E L)|right;intros _;lia]. }
 destruct Dc as [(Ev & Lo)|Hi].
 - assert (NS:~rest_strip ka m i). { intro G. apply NR. split;[exact (conj Lt (conj Ab Bt))|right;split;[exact Ev|split;[exact Lo|exact G]]]. }
   unfold rest_strip in NS. cbv zeta in NS.
   assert (Sl:(8*4^Z.of_nat (dP d)+11*Z.of_nat (dP d)+95<=rowPrice d r u)%Z).
   { rewrite Pr,Sz. destruct (Z_lt_ge_dec (lP ka i u) (8*4^Z.of_nat (lSz ka i)+11*Z.of_nat (lSz ka i)+95)) as [L|L];[exfalso;apply NS;left;exact L|(clear - NS;lia)]. }
   assert (Dl:lin3xw4_row.underLimit (dP d) (rowPrice d r u) \/ lin3xy2_lean.trainAt (dP d) (rowPrice d r u)).
   { rewrite Pr,Sz. assert (Dl:{lin3xw4_row.underLimit (lSz ka i) (lP ka i u)}+{~lin3xw4_row.underLimit (lSz ka i) (lP ka i u)}) by apply Z_le_dec.
     destruct Dl as [L|L];[left;exact L|right]. destruct (Z_le_gt_dec (15*chargeAt (lSz ka i) (lP ka i u)) (512*4^Z.of_nat (lSz ka i))) as [A|A];[exfalso;apply NS;right;left;exact (conj L A)|].
     assert (Dd:lin3xv9_deep.deepFall (lSz ka i) (lP ka i u) \/ ~lin3xv9_deep.deepFall (lSz ka i) (lP ka i u)).
     { unfold lin3xv9_deep.deepFall. destruct (lin3xu2_core.cascadeH (lSz ka i) (lSz ka i/2-1) (lP ka i u)) as [ws [[[q0 e] T] v0]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q0)+6+lin3e774_residue.scale (lSz ka i/2)) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dd as [Y|Y];[split;[change (lin3e774_residue.scale (lSz ka i)) with (4^Z.of_nat (lSz ka i))%Z;(clear - A;lia)|exact (conj Lo Y)]|exfalso;apply NS;do 2 right;split;[(clear - A;lia)|exact Y]]. }
   assert (Two:exists o fo,lin3xy2_lean.leanGives d xs h q D pm o fo (valueAt d r D 0<=AP (dP d))%Z).
   { destruct Dl as [L|L].
     - destruct (KS Ev Sl L) as (e & G). do 2 eexists. unfold lin3xy2_lean.leanGives in *. rewrite Eu' in G |- *. exact G.
     - pose proof (KT Ev L) as G. do 2 eexists. unfold lin3xy2_lean.leanGives in *. rewrite Eu' in G |- *. exact G. }
   destruct Two as (o & fo & G). exists o,fo. intro v. unfold lin3xy2_lean.leanGives in G. rewrite Eu' in G. destruct (G v) as (A & B & C & E).
   split;[exact A|]. split;[exact B|]. split;[exact C|]. intros _ Cp. apply E. rewrite val by (clear;lia). rewrite Sz. exact (Cp Ev Lo).
 - specialize (KL Hi). do 2 eexists. intro v. unfold lin3xy2_lean.leanGives in KL. rewrite Eu' in KL. destruct (KL v) as (A & B & C & E). split;[exact A|]. split;[exact B|]. split;[exact C|]. intros Sv _. exact (E Sv).
Qed.
End Lean.
(* The law of a row two dates before its deadline, at every price: paid (word cutFields), missed (rear Some), slot 3 (carries), slot 1 above and below
   352/15 X, slots 0 and 2. *)
Theorem two_law n m b i : 1<=i -> lM (level n) m i=lU (level n) m i+2 -> ~restAt (level n) m i -> ~carry_top (level n) m i -> (b=true -> ~goneAt (level n) m i) -> rowLaw n m b (carryL (level n) m i) i.
Proof.
 intros I1 Ed NR NC Gn d W xs pm F. pose proof F as F0. set (ka:=level n) in *. unfold rowFacts in F. cbv zeta in F. fold ka in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Ze & (Up & Pm) & _ & Rd & (Fh & Fc) & Pd). specialize (Pd I1).
 set (u:=lU ka m i) in *. set (D:=lM ka m i) in *. assert (Lt:u<D) by lia. assert (Up2:S u<pm) by lia. assert (Eg:u+2<=D) by (clear - D Ed u;lia).
 assert (Tb:tieN ka m i=false) by (unfold lin3yb1_ckind.tieN;apply Nat.eqb_neq;fold u D;lia). unfold rowGives.
 destruct (missN ka m i) eqn:Ms.
 - assert (Cs:carryL ka m i=false) by (unfold lin3xy2_kind.carryL;rewrite Ms;apply andb_false_r). rewrite Cs.
   destruct (lean_any2 n m i d W xs pm K I El Ek Ep R Ra Li Co Dh Mny Bw Ma U9 Big Ze Up2 Pm Fh Fc Ms NR) as (o & fo & Any).
   destruct (Any (wordN ka m i d (xs 0))) as (A & B & C & E). exists u,(wordN ka m i d (xs 0)),(Some o),(fun _:front=>fo).
   split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[|split;[lia|discriminate]].
   intros Eb Mk _. apply (E Mk). intros Ev Lo. destruct (Z_lt_ge_dec (AP (lSz ka i)) (lX ka i (lM ka m i) 0)) as [H|H];[exfalso|exact (Z.ge_le _ _ H)].
   exact (Gn Eb (conj (miss_true _ _ _ Ms) (conj Ev (conj Lo H)))).
 - assert (Cq:carryL ka m i=carryN ka m i) by (unfold lin3xy2_kind.carryL;rewrite Ms;apply andb_true_r). rewrite Cq. unfold lin3yb1_ckind.carryN. rewrite Tb. cbn [negb andb]. fold u.
   destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (thirdLength u)+sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
   assert (Pr:rowPrice d (xs 0) u=lP ka i u).
   { change (valueAt d (xs 0) u (u/2)=lX ka i u (u/2)). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
   assert (Sz:dP d=lSz ka i) by exact Ep.
   destruct (paidN ka m i) eqn:Pb;cbn [negb andb].
   + unfold lin3yb1_ckind.paidN in Pb. apply Z.leb_le in Pb. fold u in Pb.
     pose proof (lin3yb1_spare.paid_kind6 n i d W xs (thirdLength u) (sl u) D pm K ltac:(clear - I ka;lia) El Ek Ep R Ra Li Co Dh Q BigT Ze ltac:(rewrite Eu';exact Up) Pm) as G. rewrite Eu' in G.
     destruct (G ltac:(rewrite Pr,Sz;exact Pb)) as (A & B & C & E).
     exists u,(cutFields d (xs 0) (thirdLength u) (sl u)),(@None (list run->list run)),(fun _:front=>lin3x12_guard.cutFront (sl u)).
     split;[exact (end_plain _ _ _ _ _ _ A)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|discriminate].
   + unfold lin3yb1_ckind.paidN in Pb. apply Z.leb_gt in Pb. fold u in Pb.
     assert (Cap:(lP ka i u<=AP (lSz ka i))%Z).
     { destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i u)) as [A|A];[exfalso;apply (lin3xy2_kind.miss_false _ _ _ Ms);split;[exact Lt|fold u;(clear - A Pb ka u;lia)]|(clear - A ka u;lia)]. }
     assert (Far:lin3zg_frame.farTwo ka m i) by exact (or_intror (conj I1 Ed)).
     destruct (Nat.eqb_spec (sl u) 3) as [Q3|Q3].
     * apply (lin3xz0_carry.carry_law n m b i (conj Lt (conj Cap Q3))) with (W:=W);[|exact Far|exact F0].
       destruct (Z_le_dec (2*lP ka i u) (11*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso;apply NC;split;[exact (conj Lt (conj Cap Q3))|left;exact (proj1 (Z.nle_gt _ _) H)]].
     * destruct (Nat.eq_dec (sl u) 1) as [Q1|Q1];[exact (lin3xz0_mid.spent_law n m b i Lt Cap Q1 Far d W xs pm F0)|].
       exact (lin3xz0_mid.due_law n m b i Lt Cap Q3 (fun X=>False_ind _ (Q1 X)) Far d W xs pm F0).
Qed.
End lin3xy9_edge.

Module lin3xz0_deep.
(* The row of the line at an even date with a high price: y at most AP, 15 A > 352 X, any table index.
   room_kind : date 2 mod 4, or the older word fits behind the short one (lowered charge at most 26.66 X); cell_kind : date 0 mod 4, the collision cell
   399.9 X < 15 A <= 472 X, front FV (lin3xz0_cell); deep_cases : at a date 0 mod 4 one of the two always holds.
   deep_law : lin3yb1_kind.row_carry with 15 A > 352 X, farTwo -> rowLaw n m b false i, for both b. Such a row does not carry: the cascade tape is a map
   of the free tail, not a rowD.
   carryV : the carry flag to use on the line: lin3xy2_kind.carryL and 15 A <= 352 X. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape
 lin3xy2_rows.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis even_u : u mod 2=0.
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Hi : (352*4^Z.of_nat P<15*chargeAt P y)%Z.
Local Notation e := (lin3xz0_high.stripOf P y).
Local Notation back := (fun P0=>lin3xu2_row.cascadeBack P0 (lin3xz0_high.stripOf P y)).
Let U13 : 13<=u := lin3xy2_lean.u13 n i h q Big.
Let Viab := lin3xy2_lean.Vi d W xs h q R.
Let Rg := lin3xy2_lean.RA d W xs h q R.
Let Plain := lin3xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3xy2_lean.Mk n i d W xs h q El R Co Dh Big.
Let Dur := lin3xy2_lean.Du n i d W xs h q El R Li Co Dh Big.
Let Szs := lin3xy2_lean.sizes d W xs h q R.
Let Clr := lin3xy2_lean.Cl n i d W xs h q K I El Ek Ep R Ra Big.
Definition roomy : Prop := u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P e y)<=3999*4^Z.of_nat P)%Z.
Lemma over_top : (4^Z.of_nat P<=y)%Z.
Proof. destruct Szs as (_ & B & _). pose proof Hi as D. unfold lin3e772_index.chargeAt in D. clear - B D. lia. Qed.
Lemma money : (dM d<y)%Z.
Proof. destruct Szs as (_ & B & _). pose proof Mny as C. pose proof over_top as D. clear - B C D. lia. Qed.
Lemma room_date m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> roomy -> lin3xx7_link.lowDate d r u m (S i) e.
Proof.
 intros Hm Z0 Room. destruct Szs as (Ap & Sp & Bg). destruct (lin3xy2_lean.scales n i d K I Ep Fh) as (H2 & H3). destruct (lin3xy2_lean.halfP d W xs h q R) as (H1 & H4 & H5).
 assert (E1:e<=1) by (unfold lin3xz0_high.stripOf;destruct (Z.leb _ _);clear;lia). pose proof Hi as Lo. unfold lin3e772_index.chargeAt in Lo.
 unfold lin3xx7_link.lowDate. cbv zeta.
 split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3xy2_lean.Kp0 n i d K Ek)|]. split;[exact (lin3xy2_lean.rdy n i d W xs h q El R Ra Li Co Dh Big m)|]. split;[exact Hm|]. split;[clear - U13;lia|].
 split;[exact money|]. split;[clear - Lo Sp;lia|]. split;[pose proof Cap as C;clear - C Ap Sp;lia|]. split.
 - split;[exact even_u|]. split;[exact Cap|]. split;[exact (conj (lin3xz0_high.strip_on P y Bg Ap Sp Cap Hi) Room)|]. split;[exact H2|]. split;[clear - E1 H3 H2 Bg;lia|]. split;[clear - E1 H1;lia|].
   exact (lin3xy2_lean.wind n i d W xs h q K I El Ep R Co Dh Big Fh Fc).
 - split;[exact (lin3xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact (lin3xy2_lean.early n i d W xs h q K El Ek Ep R)|exact Clr].
Qed.
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
Definition deepRear := lin3xz0_slot.slotRear d xs h q back.
Lemma room_read mg : roomy -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg (lin3xw4_link.deepFront u) deepRear.
Proof.
 intros Room R0 R1. pose proof (room_date D0 Lt Zero Room) as H. destruct (lin3xx7_link.slot_deep d r u D0 (S i) e H) as (js & g & b & F & _ & Dr & Ff).
 pose proof (lin3xx7_link.low_slot d r u D0 (S i) e H) as Hs. pose proof (lin3xx7_link.row_mod d r u D0 (S i) e H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & Yp & _ & (_ & _ & (On & _) & H2 & N1 & N2 & Wd) & _).
 exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;clear;lia|]. split;[unfold lin3xw4_read.growD;destruct b;clear;lia|].
 intros q0 s Q1 Q2 Fr. unfold deepRear,lin3xz0_slot.slotRear,lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
 exact (lin3xx7_read.read_slot P (dh d) e y (proj1 Rg) (proj1 (proj2 Rg)) (proj1 (proj2 Plain)) X3 H2 N1 N2 Wd (Z.lt_le_incl _ _ Yp) Cap Hs On mg g b q0 s R0 R1 Dr Q1 Q2 Fr).
Qed.
Theorem room_kind : roomy -> lin3xy2_lean.leanGives d xs h q D0 pm deepRear (lin3xw4_link.deepFront u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro Room. pose proof (room_date D0 Lt Zero Room) as H. pose proof (lin3xx7_link.old_intact d r u D0 (S i) e H) as Old. destruct (lin3xx7_link.slot_deep d r u D0 (S i) e H) as (js & g & b' & F & Fee & _).
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & (On & _) & H2 & N1 & _ & Wd) & _). pose proof (proj2 (proj2 Szs)) as Bg. pose proof (lin3xy2_lean.scales n i d K I Ep Fh) as (_ & H3).
 refine (lin3xz0_slot.slot_kind n i d W xs h q D0 pm K I El Ek Ep R Ra Li Co Dh Mny Q Big Zero Upm Pm Fh Cap over_top back (lin3xw4_link.deepFront u) _ _ (fun mg=>room_read mg Room)).
 - exact (lin3xx7_strip.low_walk d r u Viab Ra Dur Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap H2 e N1 Wd On).
 - exact (ex_intro _ js (ex_intro _ g (ex_intro _ b' (conj F Fee)))).
Qed.
(* The collision cell *)
Hypothesis Q3 : q=3.
Lemma len_u : lin3e565_tail.thirdLength u=h.
Proof. rewrite Q3. unfold lin3e565_tail.thirdLength,lin3e565_seed.thirdDate. symmetry. apply (Nat.div_unique _ _ _ 3);clear;lia. Qed.
Lemma cell_date : u mod 4=0 -> (15*chargeAt P y<=472*4^Z.of_nat P)%Z -> lin3xy4_cell.cellDate d r u D0 (S i).
Proof.
 intros M0 Up. pose proof (lin3xz0_slot.guards_at n i d W xs h q K El Ek Ep R Ra Li Co Dh Mny Big Cap over_top D0 Lt Zero) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
 destruct Szs as (Ap & Sp & Bg). destruct (lin3xy2_lean.scales n i d K I Ep Fh) as (H2 & H3). pose proof (lin3xz0_high.strip_on P y Bg Ap Sp Cap Hi) as On. unfold lin3xz0_high.stripOf in On. rewrite (proj2 (Z.leb_le _ _) Up) in On.
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|]. split;[exact A5|]. split;[clear - U13;lia|]. split;[exact A7|]. split;[exact A8|]. split;[exact A9|]. split.
 - split;[exact even_u|]. split;[exact Cap|]. split;[exact (conj On M0)|]. split;[exact H2|]. split;[clear - H3 H2 Bg;lia|]. split;[apply Nat.le_0_l|].
   exact (lin3xy2_lean.wind n i d W xs h q K I El Ep R Co Dh Big Fh Fc).
 - split;[exact A10|]. split;[exact (lin3xy2_lean.early n i d W xs h q K El Ek Ep R)|exact Clr].
Qed.
Theorem cell_kind : u mod 4=0 -> (15*chargeAt P y<=472*4^Z.of_nat P)%Z -> (3999*4^Z.of_nat P<150*chargeAt P y)%Z ->
 lin3xy2_lean.leanGives d xs h q D0 pm (lin3xz0_slot.slotRear d xs h q (fun P0=>lin3xu2_row.cascadeBack P0 0)) FV ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intros M0 Up Dn. pose proof (cell_date M0 Up) as H. pose proof len_u as Lu.
 assert (Ph:u=thirdDate (lin3e565_tail.thirdLength u)+3) by (rewrite Lu,Q3;reflexivity).
 destruct (lin3xy4_cell.slot_cell d r u D0 (S i) H Ph) as (js & gf & F & Fee & _). pose proof (lin3xy4_cell.old_intact d r u D0 (S i) H) as Old.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & (On & _) & H2 & N1 & _ & Wd) & _). pose proof (proj2 (proj2 Szs)) as Bg. pose proof (lin3xy2_lean.scales n i d K I Ep Fh) as (_ & H3).
 refine (lin3xz0_slot.slot_kind n i d W xs h q D0 pm K I El Ek Ep R Ra Li Co Dh Mny Q Big Zero Upm Pm Fh Cap over_top (fun P0=>lin3xu2_row.cascadeBack P0 0) FV _ _ _).
 - exact (lin3xx7_strip.low_walk d r u Viab Ra Dur Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap H2 0 N1 Wd On).
 - do 3 eexists. exact (conj F Fee).
 - intros mg R0 R1. exact (lin3xz0_cell.cell_read ka i d r u D0 (PeanoNat.Nat.lt_le_incl _ _ K7) I El Ek Ep Ph H (proj2 Big) Dn Up mg R0 R1).
Qed.
Lemma deep_cases : roomy \/ (15*chargeAt P y<=472*4^Z.of_nat P)%Z /\ (3999*4^Z.of_nat P<150*chargeAt P y)%Z.
Proof.
 destruct Szs as (Ap & Sp & Bg). pose proof Cap as C. unfold roomy,lin3xz0_high.stripOf. destruct (Z.leb_spec (15*chargeAt P y) (472*4^Z.of_nat P)) as [L|L].
 - destruct (Z_lt_ge_dec (3999*4^Z.of_nat P) (150*chargeAt P y)) as [T|T];[right;exact (conj L T)|]. left. right. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. clear - T. lia.
 - left. right. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. rewrite !lin3e774_residue.scaleS. change (4^Z.of_nat P)%Z with (scale P) in *. unfold lin3e772_index.chargeAt in *.
   replace (2*(4*scale P)+0)%Z with (2*scale P*4)%Z by ring. rewrite Z.div_mul by discriminate. clear - C Ap Sp. lia.
Qed.
End One.
Theorem deep_law n m b i : lin3yb1_kind.row_carry (level n) m i -> (352*4^Z.of_nat (lin3yb1_date.lSz (level n) i)<15*chargeAt (lin3yb1_date.lSz (level n) i) (lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i)))%Z -> lin3zg_frame.farTwo (level n) m i -> lin3yb1_kindA.rowLaw n m b false i.
Proof.
 intros (Lt & Cap & Sl) Hi Far d W xs pm F. pose proof (lin3zg_frame.row_frame _ _ _ _ _ _ _ F Far) as Fr. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F,Fr. fold ka u D in F,Fr.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & _).
 destruct Fr as ((Upm & Eg) & Mp0 & (Q & Eu' & BigT) & (Pr & Sz) & V8 & Wd & Lw).
 assert (M0:u mod 4=0). { rewrite <-Eu',Sl. unfold lin3e565_seed.thirdDate. replace (9+4*lin3e565_tail.thirdLength u+3) with (0+(3+lin3e565_tail.thirdLength u)*4) by (clear - u;lia). rewrite Nat.Div0.mod_add. reflexivity. }
 assert (M2:u mod 2=0) by (clear - M0;pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.mod_upper_bound u 2 ltac:(discriminate));lia).
 rewrite <-Pr,<-Sz in Cap,Hi.
 assert (G:exists o f,lin3xy2_lean.leanGives d xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm o f ((valueAt d (xs 0%nat) D 0<=AP (dP d))%Z \/ spentMark d (xs 0) D)).
 { pose proof (room_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G1. pose proof (cell_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G2.
   pose proof (deep_cases d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) R) as Dc. rewrite Eu' in G1,G2,Dc.
   destruct (Dc Cap) as [Rm|(L1 & L2)];do 2 eexists;[exact (G1 Upm Pm Fh Fc M2 Cap Hi Rm)|exact (G2 Upm Pm Fh Fc M2 Cap Hi Sl M0 L1 L2)]. }
 destruct G as (o & f & G). destruct (G (returnFields d (xs 0) u)) as (A & B & C & E). rewrite Eu' in A,B,C,E.
 exists u,(returnFields d (xs 0) u),(Some o),(fun _:lin3f27_link.front=>f). split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|discriminate].
Qed.
(* The flag *)
Definition carryV (k m i:nat) : bool := lin3xy2_kind.carryL k m i && Z.leb (15*chargeAt (lin3yb1_date.lSz k i) (lin3yb1_date.lP k i (lin3yb1_date.lU k m i))) (352*4^Z.of_nat (lin3yb1_date.lSz k i)).
End lin3xz0_deep.

Module lin3xz0_top.
(* The carrying row of the line up to 15 A = 352 X (price about 5.87 X), any table index.
   top_ready : the word above takes the visit (hit value by lin3x93_route.hit_bandE, the row's own rectangle, lin3xx7_slot.all_edge). top_read : over 5.5
   X the slot is one gap X <= G <= 64 * 4^(Pnx P), residue 3 (lin3xv7_slot.edge_token), read by lin3xz0_low.gap_low. top_kind : row end with carry, one
   visit more, the walk at the deadline and one date past it.
   top_law : row_carry, 15 A <= 352 X, farTwo -> rowLaw n m b true i. carry_all : every row_carry that is not row_edge -> rowLaw n m b
   (lin3xz0_deep.carryV (level n) m i) i: it carries up to 352 X, not above. carryV_row : a flagged row is a row_carry; carryV_same : on a row that is
   not row_carry the flag is carryL (both false). *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape
 lin3xy2_rows.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Hi : (4^Z.of_nat P<=y)%Z.
Hypothesis Edge : (15*chargeAt P y<=352*4^Z.of_nat P)%Z.
Hypothesis Q3 : q=3.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Mp : (0<W)%Z.
Hypothesis Mid : lin3e774_residue.middle P y -> lin3e774_land.good P (dh d) (lin3e774_residue.startT P y).
Let U13 : 13<=u := lin3xy2_lean.u13 n i h q Big.
Let Viab := lin3xy2_lean.Vi d W xs h q R.
Let Rg := lin3xy2_lean.RA d W xs h q R.
Let Plain := lin3xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3xy2_lean.Mk n i d W xs h q El R Co Dh Big.
Let Dur := lin3xy2_lean.Du n i d W xs h q El R Li Co Dh Big.
Let Szs := lin3xy2_lean.sizes d W xs h q R.
Let Clr := lin3xy2_lean.Cl n i d W xs h q K I El Ek Ep R Ra Big.
Local Notation V := (lin3yb1_carry.bareOf d r u h).
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
Let Ev : u mod 2=0. Proof. rewrite Q3. unfold thirdDate. replace (9+4*h+3) with (0+(6+2*h)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. Qed.
Let Age : S (dh d)<=lin3e579_speed.speed (S i)*(u-u/2). Proof. exact (lin3xy1_cone.Age n i d h q Dh Big). Qed.
Lemma next_date : (lin3e227_upper.tollL P<=rowPrice d r (S u))%Z /\ exists jT,jT+1<=S u/2 /\ (lin3e227_upper.tollL P<=valueAt d r (S u) jT)%Z.
Proof.
 destruct (lin3yb1_paid.next_paidW ka i d r W u K7 (proj1 R) El Ek Ep Bw Mp ltac:(pose proof U13 as U;clear - U;lia) ltac:(pose proof Hi as A;pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as B;clear - A B;lia)) as (A & _ & B). exact (conj A B).
Qed.
Lemma low_price : (y<lin3e227_upper.tollL P)%Z.
Proof. destruct Szs as (Ap & Sp & _). pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf. pose proof Cap as C. clear - C Ap Sp Tf. lia. Qed.
Lemma early a : 1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a).
Proof. exact (lin3xy2_lean.early n i d W xs h q K El Ek Ep R a). Qed.
Lemma y_mod : (y mod 4=3)%Z.
Proof. exact (lin3e725_tag.plain_digit d r u (u/2) Plain ltac:(pose proof (Nat.Div0.mul_div_le u 2) as A;pose proof U13 as U;clear - A U;lia)). Qed.
Lemma rect3 : lin3x17_row.rowRect d W xs (8+4*h+3) (5+2*h).
Proof. pose proof R as R1. rewrite Q3 in R1. replace ((8+4*h+3)/2) with (5+2*h) in R1 by (apply (Nat.div_unique _ 2 _ 1);clear;lia). exact R1. Qed.
Theorem top_ready : lin3e769_ready.slotReady P y (lin3e570_slots.feeAt d r (thirdDate h)).
Proof.
 pose proof rect3 as R1. pose proof (early (S (thirdDate h)) ltac:(rewrite Q3;clear;lia)) as (B0 & B1 & _). pose proof (early (S (S (thirdDate h))) ltac:(rewrite Q3;clear;lia)) as (C0 & C1 & _).
 pose proof (proj1 Rg) as Rs. pose proof Szs as (_ & Sp & _). pose proof Hi as Lo.
 assert (Bx:(rowPrice d r (S (thirdDate h))<=y)%Z) by (clear - B0 B1 Lo;lia).
 destruct (lin3x93_route.hit_bandE P _ _ y Rs B0 ltac:(clear - B1;lia) C0 ltac:(clear - C1;lia) Bx Edge) as (H1 & H2).
 unfold lin3e769_ready.slotReady. unfold lin3e570_slots.feeAt. rewrite (lin3e271_full.train_price d _ _ (proj1 R) B0 C0), (lin3e229_hit.hit_closed _ _ _ _ Rs).
 destruct next_date as (_ & jT & Fi). pose proof Age as Ag. rewrite Q3 in Ag,Fi.
 pose proof (lin3yb1_bare.mass_b ka (S i) d W xs h D0 jT K7 ltac:(pose proof I as J;clear - J;lia) Ep R1 Ag ltac:(pose proof Lt as X;rewrite Q3 in X;exact X) Fi) as Mb.
 pose proof (lin3yb1_bare.mass_c ka (S i) d W xs h D0 jT K7 ltac:(pose proof I as J;clear - J;lia) Ep R1 Ag ltac:(pose proof Lt as X;rewrite Q3 in X;exact X) Fi) as Mc.
 assert (Y0:(0<=lin3e229_hit.hitY P (rowPrice d r (S (thirdDate h))) (rowPrice d r (S (S (thirdDate h)))) y)%Z) by (clear - H1;lia).
 destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R1)))))) (10+4*h) (5+2*h) _ _ y ltac:(clear;lia) Mb Mc Y0) as (a & j & t & Wn).
 exact (lin3xx7_slot.all_edge _ a j t _ Y0 H2 Wn).
Qed.
Theorem top_end : lin3yb1_carry.carryEnd d r h (S u) pm V /\ lin3yb1_again.keepRow d r (S u) pm.
Proof.
 destruct next_date as (Tl & jT & Fi). pose proof top_ready as Rdy. pose proof rect3 as R1. pose proof Age as Ag. pose proof low_price as Lw. pose proof Upm as Um. pose proof Marked as Mk0. pose proof Dur as Du0. pose proof Mid as Md. pose proof Edge as Eg. pose proof Hi as Lo.
 assert (Mk1:lin3e695_turn.markedFrom d r (S u)) by exact (lin3xf4_cut.marked_even d r u Ev Marked).
 rewrite Q3 in *. assert (Ji:S i<=ka) by (pose proof I as J;clear - J;lia).
 assert (Jm:S (thirdDate h+3)<D0) by exact Lt.
 pose proof (lin3yb1_bare.ready_room ka (S i) d W xs h D0 jT K7 Ji Ep R1 Ag Jm Fi) as (_ & Rm). pose proof (lin3yb1_bare.sent_up ka (S i) d W xs h D0 jT K7 Ji El Ep R1 Ag Jm Fi) as Sn.
 destruct (lin3i37_row.turn_atoms d r (S (thirdDate h+3)) (S i) Viab Ra El Li Mk1 Tl) as (Ft & Fo & Du1 & _).
 split.
 - apply (lin3yb1_carry.carry_end d r (S i) pm h);[intros a Ha;apply (lin3yb1_bare.fund d W xs h R1);clear - Ha;lia|exact Viab|exact El|exact Ra|exact Li|exact Du0|exact Du1|exact Um| |exact Tl|exact Ft|exact Fo|exact Mk0].
   exists (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)). split.
   + rewrite <-(lin3i49_form.ret_cut d r h 3 ltac:(lia)). pose proof (lin3e768_prior.phase_three d r (thirdDate h+3)) as Pt.
     assert (Tx:lin3e565_tail.thirdLength (thirdDate h+3)=h) by (unfold lin3e565_tail.thirdLength,thirdDate;symmetry;apply (Nat.div_unique _ _ _ 3);clear;lia).
     cbv zeta in Pt. rewrite Tx in Pt. exact (Pt eq_refl).
   + split;[|split;[exact Lw|split;[exact Rdy|split;[exact Rm|exact Sn]]]]. split;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as N0;clear - N0 Lo;lia|]. split;[exact Eg|exact Md].
 - split;[exact Um|]. split;[exact Viab|]. split;[exact Ra|]. split;[exact Li|].
   exact (lin3e716_iter.keep_later d r (S (thirdDate h+3)) _ (S i) Viab El Ra Du1 (Nat.Div0.div_le_upper_bound (S (thirdDate h+3)) 2 (S (thirdDate h+3)) ltac:(clear;lia)) Ft Fo Mk1).
Qed.
(* The slot *)
Theorem top_read mg : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xz0_low.slotLow P mg lin3f27_link.FE (lin3e729_slots.slotRuns P V).
Proof.
 intros R0 R1. pose proof (proj2 (proj2 Szs)) as Bg. pose proof Hi as Lo. pose proof (lin3f27_link.p4_nonneg P) as Q0.
 pose proof (lin3xv7_slot.edge_token P _ _ y Rg (proj1 (proj2 Plain)) (early (S (thirdDate h)) ltac:(rewrite Q3;clear;lia)) (early (S (S (thirdDate h))) ltac:(rewrite Q3;clear;lia)) ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as N0;clear - N0 Lo;lia) y_mod Edge) as Tk.
 cbv zeta in Tk. destruct Tk as (Gb & Gm). set (g:=lin3e768_pass.backGap P y (lin3e570_slots.feeAt d r (thirdDate h))).
 change (lin3e93_sweep.p4 P<=lin3e257_div.token P y (lin3e570_slots.feeAt d r (thirdDate h))-2<=64*lin3e93_sweep.p4 (Pnx P))%Z in Gb. change ((lin3e257_div.token P y (lin3e570_slots.feeAt d r (thirdDate h))-2) mod 4=3)%Z in Gm.
 assert (Gz:Z.of_N g=(lin3e257_div.token P y (lin3e570_slots.feeAt d r (thirdDate h))-2)%Z) by (unfold g,lin3e768_pass.backGap;clear - Gb Q0;lia).
 assert (Gr:lin3e105_skel.rN g=3) by (unfold lin3e105_skel.rN;rewrite <-Gz in Gm;change 4%Z with (Z.of_N 4) in Gm;rewrite <-N2Z.inj_mod in Gm;clear - Gm;lia).
 exists 1. split;[clear;lia|]. split;[clear;lia|]. intros y0 s Y Lim H.
 exact (lin3xz0_low.gap_low mg P g y0 s R0 R1 ltac:(clear - Bg;lia) Gr ltac:(rewrite Gz;exact Gb) Y Lim H).
Qed.
Let Two5 : S u/2=u/2. Proof. exact (lin3xd7_spent.half_evenS u Ev). Qed.
Lemma top_saved m mg fr lo hi : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r (S u) m+4<=lin3e714_train.limit P ->
 lin3xv4_link.walkB mg P (fr,3) (lin3f27_link.FE,3) lo hi (rowGrow d r (S u) m) 1 (runM d r (S u) m V None).
Proof.
 intros Hm Z0 R0 R1 L1 L2. pose proof (lin3xz0_slot.guards_at n i d W xs h q K El Ek Ep R Ra Li Co Dh Mny Big Cap Hi m Hm Z0) as H.
 unfold runM,fromM,slotM. rewrite Two5.
 exact (lin3xz0_low.Saved.saved_low d r u m (proj2 (proj2 Szs)) Plain (lin3xz0_slot.row_okay n i d W xs h q K I El Ek Ep R Ra Li Big) Hm (lin3xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0) (lin3xz0_layer.layers d r u m (S i) H) Ev
  (lin3e729_slots.slotRuns P V) lin3f27_link.FE mg fr lo hi (top_read mg R0 R1) R0 R1 L1 L2).
Qed.
Theorem top_kind : lin3yb1_carry.carryEnd d r h (S u) pm V /\ lin3yb1_again.keepRow d r (S u) pm /\ lin3xy2_rows.linkM false d r (S u) D0 D0 V None (fun _=>lin3f27_link.FE) /\
 ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0 -> lin3xy2_rows.linkM true d r (S u) D0 (S D0) V None (fun _=>lin3f27_link.FE)).
Proof.
 destruct top_end as (A & B). split;[exact A|]. split;[exact B|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1). exact (top_saved D0 mg fr lo hi Lt Zero R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ L1 L2;destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1).
   + refine (top_saved (S D0) mg fr lo hi ltac:(pose proof Lt as X;clear - X;lia) _ R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + pose proof (lin3xz0_slot.guards_at n i d W xs h q K El Ek Ep R Ra Li Co Dh Mny Big Cap Hi D0 Lt Zero) as H. pose proof (proj2 (proj2 Szs)) as Bg.
     assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     assert (T0:(0<=lin3e227_upper.tollL P)%Z) by (pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf;destruct Szs as (_ & Sp1 & _);clear - Tf Sp1;lia).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked (lin3xz0_slot.money d W xs h q R Mny Hi) (D0-S u)) as (_ & _ & _ & Dg & _). replace (S u+(D0-S u)) with D0 in Dg by (pose proof Lt as X;clear - X;lia).
     unfold runM,fromM,slotM. rewrite Two5.
     exact (lin3xz0_low.Gone.gone_low d r u D0 Bg Plain Ra Li ltac:(clear - U13;lia) Ev Lt Clr (lin3xz0_layer.layers d r u D0 (S i) H) Sp (lin3xy2_lean.two_marks d r D0 ltac:(pose proof Lt as X;clear - X U13;lia) Au Sp) Dg T0
       (lin3e729_slots.slotRuns P V) _ mg fr lo hi (top_read mg R0 R1) R0 R1 (Nf eq_refl) (lin3xy2_lean.floor_low d mg lo L1) L2).
Qed.
End One.
Theorem top_law n m b i : lin3yb1_kind.row_carry (level n) m i -> (4^Z.of_nat (lin3yb1_date.lSz (level n) i)<=lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i))%Z -> (15*chargeAt (lin3yb1_date.lSz (level n) i) (lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i))<=352*4^Z.of_nat (lin3yb1_date.lSz (level n) i))%Z -> lin3zg_frame.farTwo (level n) m i -> lin3yb1_kindA.rowLaw n m b true i.
Proof.
 intros (Lt & Cap & Sl) Lo Edge Far d W xs pm F. pose proof (lin3zg_frame.row_frame _ _ _ _ _ _ _ F Far) as Fr. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F,Fr. fold ka u D in F,Fr.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & _).
 destruct Fr as ((Upm & Eg) & Mp0 & (Q & Eu' & BigT) & (Pr & Sz) & V8 & Wd & Lw).
 rewrite <-Pr,<-Sz in Cap,Lo,Edge.
 pose proof (top_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G. rewrite Eu' in G.
 destruct (G Upm Pm Fh Cap Lo Edge Sl Bw Mp0 (lin3xz0_mid.middle_good _ _ _ Wd)) as (A & B & C & E).
 exists (S u),(lin3yb1_carry.bareOf d (xs 0) u (lin3e565_tail.thirdLength u)),(@None (list run->list run)),(fun _:lin3f27_link.front=>lin3f27_link.FE).
 split;[exact (conj A eq_refl)|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|intros _ fr;discriminate].
Qed.
(* All carrying rows *)
Theorem carry_far n m b i : 7<=level n -> lin3yb1_kind.row_carry (level n) m i -> lin3zg_frame.farTwo (level n) m i -> lin3yb1_kindA.rowLaw n m b (lin3xz0_deep.carryV (level n) m i) i.
Proof.
 intros K H E. set (X:=(4^Z.of_nat (lin3yb1_date.lSz (level n) i))%Z). set (y:=lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i)). set (A:=chargeAt (lin3yb1_date.lSz (level n) i) y).
 destruct (Z_lt_ge_dec (352*X) (15*A)) as [G|G];[unfold A,X,y in G;unfold lin3xz0_deep.carryV;rewrite (proj2 (Z.leb_gt _ _) G),andb_false_r;exact (lin3xz0_deep.deep_law n m b i H G E)|].
 assert (F:lin3xz0_deep.carryV (level n) m i=true). { unfold lin3xz0_deep.carryV. rewrite (lin3xz0_carry.carry_on _ _ _ K H). apply Z.leb_le. unfold A,X,y in G. lia. }
 rewrite F. destruct (Z_lt_ge_dec (11*X) (2*y)) as [T|T].
 - assert (X0:(0<=X)%Z) by (apply Z.pow_nonneg;lia). exact (top_law n m b i H ltac:(unfold X,y in *;lia) ltac:(unfold A,X,y in G;lia) E).
 - exact (lin3xz0_carry.carry_law n m b i H ltac:(unfold X,y in T;lia) E).
Qed.
Theorem carry_all n m b i : 7<=level n -> lin3yb1_kind.row_carry (level n) m i -> ~lin3yb1_kind.row_edge (level n) m i -> lin3yb1_kindA.rowLaw n m b (lin3xz0_deep.carryV (level n) m i) i.
Proof. intros K H E. exact (carry_far n m b i K H (lin3zg_frame.edge_far _ _ _ (proj1 H) (proj1 (proj2 H)) E)). Qed.
(* The flag for a level theorem, and the rows that do not carry. *)
Theorem carryL_row k m i : lin3xy2_kind.carryL k m i=true -> lin3yb1_kind.row_carry k m i.
Proof.
 intros C. unfold lin3xy2_kind.carryL in C. apply andb_prop in C as [C Nm]. apply negb_true_iff in Nm. unfold lin3yb1_ckind.carryN,lin3yb1_ckind.tieN,lin3yb1_ckind.paidN in C. apply andb_prop in C as [C Q3]. apply andb_prop in C as [T Pb]. apply Nat.eqb_eq in Q3. apply negb_true_iff in T,Pb. apply Nat.eqb_neq in T. apply Z.leb_gt in Pb.
 assert (Ltd:lin3yb1_date.lU k m i<lin3yb1_date.lM k m i) by (pose proof (lin3yb1_date.date_dead k m i);lia). split;[exact Ltd|]. split;[|exact Q3].
 destruct (Z_lt_ge_dec (AP (lin3yb1_date.lSz k i)) (lin3yb1_date.lP k i (lin3yb1_date.lU k m i))) as [A|A];[exfalso;apply (lin3xy2_kind.miss_false _ _ _ Nm);split;[exact Ltd|lia]|lia].
Qed.
Theorem carryV_row k m i : lin3xz0_deep.carryV k m i=true -> lin3yb1_kind.row_carry k m i /\ (15*chargeAt (lin3yb1_date.lSz k i) (lin3yb1_date.lP k i (lin3yb1_date.lU k m i))<=352*4^Z.of_nat (lin3yb1_date.lSz k i))%Z.
Proof. intro H. unfold lin3xz0_deep.carryV in H. apply andb_prop in H as [A B]. split;[exact (carryL_row _ _ _ A)|apply Z.leb_le;exact B]. Qed.
Theorem carryV_same k m i : ~lin3yb1_kind.row_carry k m i -> lin3xz0_deep.carryV k m i=lin3xy2_kind.carryL k m i.
Proof. intro N. unfold lin3xz0_deep.carryV. destruct (lin3xy2_kind.carryL k m i) eqn:E;[exfalso;exact (N (carryL_row _ _ _ E))|reflexivity]. Qed.
End lin3xz0_top.

Module lin3yb1_grow5.
(* The growth of the rows for a last visit up to six later than the last turn (grow_own6): the growth sum with one more visit of every row stays under 8
   T. *)
(* The growth up to six visits later. *)
Import lin3e221_loop lin3ex6u_y01h_free.
Local Open Scope Z_scope.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Theorem grow_own6 n z CR QE : level n=z+7 -> 9<=level n -> lin3yb1_date.topDatesL (level n) (lin3yb1_own.rootM (level n)) ->
 lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) -> lin3h92_meter.lastTurnL (level n)<=QE<=6+lin3h92_meter.lastTurnL (level n) ->
 let k:=level n in let m:=lin3yb1_own.rootM (level n) in
 lin3xf3_ofree.growthO (Z.of_nat (lin3e35_kap.P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>(Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j)+1)%Z).
Proof.
 intros Kz K9 Tp Hc Hq. cbv zeta. set (k:=level n) in *. set (m:=lin3yb1_own.rootM k) in *. set (F:=4^(5+z)).
 pose proof (lin3yb1_own.own_band n z Kz K9) as (B1 & B2 & B3 & B4 & B5 & B6). fold k F in B1,B2,B3,B4,B5,B6. pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec. fold k m in Ec.
 set (C:=lin3yb1_own.rootC k) in *. set (Q:=lin3h92_meter.lastTurnL k) in *. set (p:=lin3e35_kap.P0K k) in *.
 pose proof (lin3yb1_date.Lo_top k m K9 Tp) as Lo. pose proof (lin3yb1_date.date_dead k m) as De.
 set (U:=lin3yb1_date.lU k m) in *. set (D:=lin3yb1_date.lM k m) in *.
 assert (D0:D 0=S m) by reflexivity.
 assert (Nx:forall i,D (S i)*4+9<=U i \/ U i<9).
 { intro i. unfold D. rewrite lin3yb1_date.dead_S. unfold lin3e565_tail.thirdLength. fold U. pose proof (Nat.Div0.mul_div_le (U i-9) 4). clear - H U;lia. }
 assert (Sm:forall i,i+5<=k -> D i<=S m).
 { induction i as [|i IH];intro I;[(clear - D D0 m;lia)|]. specialize (IH ltac:(lia)). pose proof (De i) as E. fold U D in E. destruct (Nx i) as [N|N];[(clear - D E IH N U m; lia)|]. pose proof (Lo i ltac:(clear - I k;lia)). pose proof (lin3yb1_date.Fl_low (k-5-i)). clear - D H H0 N U k m;lia. }
 pose proof (lin3yb1_grow.grow_rows k (Z.of_nat p) (fun i=>Z.of_nat (U i)) (fun i=>Z.of_nat (D i)) ltac:(clear - p;lia)) as Gr.
 specialize (Gr (fun i I=>proj1 (Nat2Z.inj_le _ _) (Lo i I)) (fun i _=>proj1 (Nat2Z.inj_le _ _) (De i))).
 specialize (Gr ltac:(intros i I;destruct (Nx i) as [N|N];[(clear - D N U; lia)|pose proof (Lo i ltac:((clear - I k; lia)));pose proof (lin3yb1_date.Fl_low (k-5-i));(clear - D H H0 N U k; lia)]) ltac:(intros i I;pose proof (Sm i I);(clear - B2 B5 B6 C D D0 Ec F H K9 Kz k m p; lia))).
 specialize (Gr (k-5) 0 ltac:(clear - K9 k;lia)).
 pose proof (lin3yb1_grow3.more_rows (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>Z.of_nat (D (S j))) (k-5) ltac:(clear - p;lia) 0) as Mo.
 pose proof (lin3yb1_date.two_date k m K9 Tp) as E2. fold U in E2. rewrite E2.
 assert (Eg:forall a i,i+a<=S (k-6) -> growS (Z.of_nat p) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>(Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j)+1)%Z) i a=
   growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>(Z.of_nat (D (S j))+1)%Z) i a).
 { induction a as [|a IH];intros i I;[reflexivity|]. cbn [growS]. rewrite (IH (S i) ltac:((clear - I k; lia))),(lin3yb1_date.row_date k m K9 Tp i ltac:((clear - I K9 k; lia))),lin3yb1_date.row_dead. reflexivity. }
 unfold lin3xf3_ofree.growthO. rewrite (Eg (S (k-6)) 0 (le_n _)). replace (S (k-6)) with (k-5) by (clear - K9 k;lia). clear Eg.
 pose proof (lin3yb1_grow.size_pow (Z.of_nat p) (S (k-5))) as St. pose proof (lin3yb1_grow.size_pow (Z.of_nat p) 0) as S0.
 pose proof (Lo 0 ltac:(clear - K9 k;lia)) as L0. fold U in L0. pose proof (De 0) as DU. fold U D in DU. rewrite D0 in DU.
 replace (k-5-0) with (k-5) in * by (clear - k; lia). apply Nat2Z.inj_le in L0. rewrite lin3yb1_grow.Fl_pow in *.
 replace (0+(k-5)) with (k-5) in Gr,Mo by (clear - k;lia).
 assert (Ez:Z.of_nat F=(64*4^Z.of_nat (k-5))%Z).
 { unfold F. rewrite Nat2Z.inj_pow. replace (Z.of_nat (5+z)) with (3+Z.of_nat (k-5))%Z by (clear - K9 Kz k;lia). rewrite Z.pow_add_r by (clear - K9 k;lia). reflexivity. }
 replace (Z.of_nat (S (k-5))+1)%Z with (Z.of_nat (k-5)+2)%Z in St by (clear - k;lia).
 change (Z.of_nat 0+1)%Z with 1%Z in *. change (Z.of_nat 0+2)%Z with 2%Z in *. change (4^1)%Z with 4%Z in *. rewrite Z.pow_add_r in St,Gr,Mo by (first [clear - K9 k; lia | clear; lia | lia]). change (4^2)%Z with 16%Z in St,Gr,Mo. change (Z.of_nat 0+1)%Z with 1%Z in *. change (Z.of_nat 0+2)%Z with 2%Z in *. change (4^1)%Z with 4%Z in *. change (4^2)%Z with 16%Z in *.
 clearbody F U D C Q p m. revert Mo Gr St S0 L0 DU B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq. generalize (growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>(Z.of_nat (D (S j))+1)%Z) 0 (k-5)) (growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>Z.of_nat (D (S j))) 0 (k-5)) (sizeZ (Z.of_nat p) (S (k-5))) (sizeZ (Z.of_nat p) 0) (4^Z.of_nat (k-5))%Z (lin3yb1_own.rootT k).
 clearbody k. clear. intros g1 g s8 s0 q t Mo Gr St S0 L0 DU B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq. unfold growB.
 set (u:=Z.of_nat (U 0)) in *. clearbody u. set (W:=(24*Z.of_nat p+56)%Z) in *.
 assert (Q1:(1<=q)%Z) by lia. assert (W1:(56<=W)%Z) by (unfold W;lia).
 assert (M1:(100*Z.of_nat m<=5312*q)%Z) by lia.
 assert (Tm:(3*((Z.of_nat m+2-u)*(s0+3))+(u-(52*q-3))*(4*W+1)<=(2*q+5)*(4*W+1))%Z).
 { replace (3*((Z.of_nat m+2-u)*(s0+3)))%Z with ((Z.of_nat m+2-u)*(4*W+1))%Z by (rewrite (Z.mul_comm 3),<-Z.mul_assoc;f_equal;lia). rewrite <-Z.mul_add_distr_r. apply Z.mul_le_mono_nonneg_r;lia. }
 assert (Rt:(3*((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3))<=(8*q+4)*(W+1))%Z).
 { replace (3*((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3)))%Z with ((Z.of_nat QE+1-Z.of_nat CR)*(W+1))%Z by (unfold W;ring). apply Z.mul_le_mono_nonneg_r;lia. }
 replace (4*W+1)%Z with (4*W+1)%Z in Gr by reflexivity.
 replace ((2*q+5)*(4*W+1))%Z with (8*(q*W)+2*q+20*W+5)%Z in Tm by ring. replace ((8*q+4)*(W+1))%Z with (8*(q*W)+8*q+4*W+4)%Z in Rt by ring.
 replace (2*((q*16-16)*W))%Z with (32*(q*W)-32*W)%Z in Gr,Mo by ring. replace (q*16*W)%Z with (16*(q*W))%Z in St by ring.
 assert (QW:(W<=q*W)%Z) by (rewrite <-(Z.mul_1_l W) at 1;apply Z.mul_le_mono_nonneg_r;(clear - Q1 W W1;lia)).
 assert (QQ:(56*q<=q*W)%Z) by (rewrite (Z.mul_comm 56);apply Z.mul_le_mono_nonneg_l;(clear - Q1 W W1;lia)).
 assert (Pw:(24*Z.of_nat p+56=W)%Z) by reflexivity. clearbody W.
 assert (Qb:(Z.of_nat QE<=300*q+300)%Z) by lia.
 clear B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq DU L0.
 revert M1 Qb Mo Gr St S0 Tm Rt QW QQ Pw W1 Q1. generalize (q*W)%Z ((u-(52*q-3))*(4*W+1))%Z ((Z.of_nat m+2-u)*(s0+3))%Z ((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3))%Z.
 clear. intros. lia.
Qed.
End lin3yb1_grow5.

Module lin3yb1_line5.
(* missing k : the line's root price lies between AP and the toll at its date (either parity). *)
Import lin3r_rules lin3e35_kap lin3e20_zone lin3e41_tow lin3e221_loop lin3e223_place.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootS := lin3yb1_root.rootS.
Local Opaque lin3h68_root.rootDateL.
Definition missing (k:nat) : Prop := lin3yb1_root.ROOT_miss_odd k \/ lin3yb1_root.ROOT_miss_even k.
(* A missing root does not pay at C. *)
Lemma miss_start k : missing k -> rootS k=S (rootC k).
Proof.
 intro H. unfold lin3yb1_root.rootS. destruct (lin3yb1_root.pays_dec k) as [Py|_];[exfalso|reflexivity].
 destruct H as [(_ & Np & _)|(Ev & Pr & _)];[exact (Np Py)|]. destruct (lin3x10_root.half_even _ Ev) as (Mk & _). unfold lin3yb1_root.rootX in Pr. rewrite Mk in Pr.
 destruct Py as [A|[A _]];[|lia]. change (lin3e227_upper.tollL (upperP k)<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (rootC k) (rootC k/2))%Z in A. lia.
Qed.
End lin3yb1_line5.

Module lin3yb1_edgeM.
(* Every root of the line as a law over maps, lin3yb1_stepM.rootLawE. k = level N = 1 mod 4, k >= 9, m = rootM k, start rootS k, X = 4^P, P = upperP k.
   edge_lawM : C = 4m+15 with 15 A <= 352 X (A = 12P+16+4 rootX): the root visits row two once more (M before, M1 after). The low root (2 rootX <= 11 X)
   is a case of it. root_any : every other root has a law that leaves the rows as they are, the root row at most 3P+10 deeper than rowGrow. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation FE := lin3f27_link.FE.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
(* the visit of row two by the root, over maps *)
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation slack := lin3yb1_mlaw.slack.
Local Notation edge3 := lin3yb1_edge5.edge3.
Local Notation rootLawE := lin3yb1_stepM.rootLawE.
Local Notation visitedMap := lin3xy2_low.visitedMap.
Notation rootSees N m := (visitedMap (Pnx (upperP (level N))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m))) (only parsing).
Theorem edge_refusalM n m (M M1:list run->list run) : 7<=level n -> level n<=16*m+43 -> lin3yb1_edge1.edgeRootAt n m ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) -> rootSees n m M M1 ->
 forall (FbN:N) X (c:Q*tape),lin3w09_root.callEnd n m FbN [] (M X) c -> exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) FbN [] (M1 X) dst.
Proof.
 intros K HD At3 Room Vis FbN X c (T1 & post1 & Fr & Y & W2). pose proof At3 as (Lim & Over & Price & Rt & Late).
 destruct (lin3x03_root.root_quietC n m 3 ltac:(clear;lia) HD K Lim Room FbN T1 post1 c Y Fr) as (c1 & R1 & (Far & O & Fu & _)).
 rewrite (lin3xf3_root.third_row n m) in Far,O,Fu.
 destruct (Vis X) as (w & T2 & Act & End).
 pose proof (lin3xf3_amount.over_amountL (level n) 0 0 0 (S m) K ltac:(apply Lim;unfold lin3x03_mid.cutDate;clear;lia)) as Amt.
 replace (2*S m+4) with (2*m+4+2) in Amt by (clear;lia). replace (2*m+4+2-2) with (2*m+4) in Amt by (clear;lia).
 rewrite <-Amt in Act.
 destruct (lin3yb1_edge1.edge_step n m K HD Lim Over Price Rt Late FbN T1 post1 c1 _ T2 w Far Fu W2 Act) as (c2 & R2 & F2 & S2).
 assert (O2:lin3e505_clock.ordinary (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m)).
 { pose proof (@lin3h15_e505_clock.next_ordinary true (level n) _ _ O) as N. rewrite (@lin3h17_e512_turn.restart_fields true) in N. exact N. }
 destruct (lin3x08_root.ready_refusal n (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) K (lin3yb1_edge1.edge_root_ready n m K At3) FbN T2 w c2 [] (M1 X) ltac:(clear;lia) O2 S2 F2 End) as (dst & R3 & At).
 exists dst. split;[|exact At].
 exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ R2 R3))).
Qed.
Theorem edge_lawM N m (M M1:list run->list run) : let C:=lin3x03_mid.cutDate m 3 in 7<=level N -> level N<=16*m+43 ->
 lin3yb1_edge5.edgeR N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) -> rootSees N m M M1 ->
 rootLawE (slack N) N m (S C) (2*m+8) (fun X=>lin3e20_zone.trailRuns [lin3yb1_edge2.edgeGap N m] X) (FE,3) M M1.
Proof.
 intros C K7 HD (Th & X0) Room Vis. pose proof Th as (Lim & Over & Price & Wd & LateC). pose proof Price as (Odd & _ & Cap).
 pose proof (lin3yb1_edge1.edge_root_ready N m K7 Th) as Rd. fold C in Rd,LateC,Lim,Over,Price,Odd,Cap.
 assert (Mk:markerAt 2 C=2*m+8 /\ markerAt 2 (S C)=2*m+8 /\ S C/2=2*m+8).
 { unfold C,lin3x03_mid.cutDate,lin3e259_index.markerAt. split;[|split];symmetry;[apply (Nat.div_unique _ 2 _ 0)|apply (Nat.div_unique _ 2 _ 1)|apply (Nat.div_unique _ 2 _ 0)];clear;lia. }
 destruct Mk as (Mk & Mk1 & Hf).
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3e105_skel.rN (lin3yb1_edge2.edgeGap N m)=3 /\ (lin3e93_sweep.p4 (upn N)<=Z.of_N (lin3yb1_edge2.edgeGap N m)<=64*lin3e93_sweep.p4 (Pnx (upn N)))%Z).
 { apply (lin3yb1_edge2.edge_slot N m K7);rewrite EC;[exact Lim|exact X0|exact Wd]. }
 assert (Pb:512<=upn N) by (pose proof (proj1 (lin3e38_lvl.regPL (level N) 1 ltac:(clear - K7;lia))) as B;change (lin3e38_lvl.PL (level N) 1) with (upn N) in B;revert B;generalize (upn N);clear;intros;lia).
 pose proof (lin3yb1_edge2.edge_read (upn N) _ Pb (proj1 Sl) (proj2 Sl)) as Rdg.
 split;[rewrite <-Mk1;exact Rd|]. split;[rewrite Hf;clear;lia|]. split.
 { apply (lin3ya7_roots.tags_first N C (2*m+8) K7);[unfold C,lin3x03_mid.cutDate;clear;lia|]. intros j J. destruct (lin3h70_root.bottom_readyL true (level N) (PeanoNat.Nat.lt_le_incl _ _ K7)) as [V _]. rewrite Mk in Cap.
   refine (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 N) (r0 N) C j C (2*m+8) (proj1 V) (proj1 (proj2 (proj2 V))) _ _ (le_n _) _) Cap);unfold C,lin3x03_mid.cutDate;clear - J;lia. }
 split;[|exact (lin3yb1_stepM.footE_X _ _ _ _ _ (lin3yb1_mlaw.foot_read N (S C) (2*m+8) _ FE 1 ltac:(rewrite Hf;apply le_n) Rdg ltac:(clear;lia)))].
 intros FbN X c H. destruct (edge_refusalM N m M M1 K7 HD Th Room Vis FbN X c H) as (dst & Run & At). exists dst. split;[exact Run|]. rewrite <-Mk1. exact At.
Qed.
(* A law that leaves the rows as they are *)
Definition rootKeeps (N:nat) : Prop := exists ex h Br f,ex<=3*upn N+10 /\ forall M:list run->list run,rootLawE ex N (rootM (level N)) (rootS (level N)) h Br (f,3) M M.
Section Root.
Variables (N z:nat).
Local Notation k := (level N).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Let K7 : 7<=k. Proof. clear - K9. lia. Qed.
Let P512 : 512<=upn N. Proof. pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(clear - K7;lia))) as B. change (lin3e38_lvl.PL k 1) with (upn N) in B. revert B. generalize (upn N). clear. intros. lia. Qed.
Lemma keeps_law h Br f : lin3ya7_step.rootLaw N (rootM k) (rootS k) h Br (f,3) -> rootKeeps N.
Proof. intro RL. exists 0,h,Br,f. split;[clear;lia|]. intro M. exact (lin3yb1_stepM.lawE_M _ _ _ _ _ _ _ _ (lin3xy2_step.law_map _ _ _ _ _ _ M RL)). Qed.
Lemma keeps_deep : rootS k=S (rootC k) -> lin3yb1_mroot.lawful N -> rootKeeps N.
Proof.
 intros Es (Br & f & RL). exists (slack N),(S (rootC k)/2),Br,f. split;[unfold lin3yb1_mlaw.slack;clear - P512;lia|]. intro M. rewrite Es. exact (lin3yb1_stepM.lawE_X _ _ _ _ _ _ M RL).
Qed.
Lemma keeps_extra : lin3yb1_root.ROOT_extra k -> rootKeeps N.
Proof.
 intro Rx. pose proof (lin3xx9_cover.extra_facts N K9 K41 Rx) as Fx. pose proof (proj1 (proj2 Fx)) as O.
 pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_date N _ Kz K9) as (Ed & T3). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. pose proof (lin3yb1_own.own_depth N _ Kz K9) as HD.
 assert (T13:rootT k=1 \/ rootT k=3).
 { pose proof (Nat.div_mod (rootC k) 2 ltac:(discriminate)) as D. rewrite O in D. clear - D Ec T3. lia. }
 assert (Es:rootS k=S (rootC k)) by (destruct Rx as (_ & Np & _);unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|reflexivity]).
 pose proof (lin3xx9_root.law_extra N (rootM k) (rootT k) T13 K7 HD) as LX. cbv zeta in LX. rewrite <-Ed in LX.
 destruct (LX Fx Bg (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q (Nat.lt_le_incl _ _ H))) as (f & RL).
 do 4 eexists. split;[|intro M;rewrite Es;exact (lin3yb1_stepM.lawE_G _ _ _ _ _ _ _ M RL)]. clear - P512. lia.
Qed.
Theorem root_any QE : rootS k<=QE -> (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> rootKeeps N \/ edge3 k.
Proof.
 intros Late Zq. destruct (lin3yb1_root.root_cover N _ Kz K9 K41 QE Late Zq) as [(h & Br & f & RL)|G];[left;exact (keeps_law h Br f RL)|].
 assert (Ms:lin3yb1_line5.missing k -> rootKeeps N).
 { intro Ms. apply (keeps_deep (lin3yb1_line5.miss_start _ Ms)). destruct Ms as [Ms|Ms];[exact (lin3yb1_mroot.miss_odd N _ Kz K9 K41 Ms)|exact (lin3yb1_mroot.miss_even N _ Kz K9 K41 Ms)]. }
 destruct G as [G|[G|[G|[G|(T3 & Np & Cap)]]]];[left;exact (keeps_extra G)|left;exact (Ms (or_introl G))|left;exact (Ms (or_intror G))| |].
 - left. destruct (lin3xy3_cover.occ_one_law N _ Kz K9 K41 G) as (h & Br & f & RL). exact (keeps_law h Br f RL).
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt (upperP k) (rootX k)) (352*4^Z.of_nat (upperP k))) as [H|H];[right;exact (conj T3 (conj Np H))|left].
   apply keeps_deep;[|exact (lin3yb1_ladder3.high_three N _ Kz K9 K41 T3 Cap (Z.gt_lt _ _ H))].
   unfold lin3yb1_root.rootS. destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|reflexivity].
Qed.
End Root.
End lin3yb1_edgeM.

Module lin3yb1_lineR.
(* endsAt k : the line level k has a stop in one of its four endings. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation LinePass := lin3xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Opaque lin3h68_root.rootDateL.
Definition endsAt (k:nat) : Prop := LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4).
Section Level.

End Level.
End lin3yb1_lineR.

Module lin3yb1_line9.
(* The row laws of the line with leaning rows.
   rowGapS : a missed row outside the leaning laws, a row near its deadline, or a carrying row in lin3yb1_ckind6.carryGap. lawS : every other untied row
   has its law; the spent rows go by lin3xz0_mid.spent_lawC. *)
(* The named cases, and the law of every other row. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Opaque lin3h68_root.rootDateL.
Definition rowGapS (k m i:nat) : Prop := lin3xy2_kind.rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_ckind6.carryGap k m i.
Theorem lawS n m b i : ~rowGapS (level n) m i -> (b=true -> ~lin3yb1_kind9.goneAt (level n) m i) -> lin3yb1_date.lU (level n) m i<lin3yb1_date.lM (level n) m i -> lin3yb1_kindA.rowLaw n m b (lin3xy2_kind.carryL (level n) m i) i.
Proof.
 intros NG Gn Lt.
 assert (Ds:{lin3yb1_kind.row_high2 (level n) m i \/ lin3yb1_kind.row_mid2 (level n) m i}+{~(lin3yb1_kind.row_high2 (level n) m i \/ lin3yb1_kind.row_mid2 (level n) m i)}) by (unfold lin3yb1_kind.row_high2,lin3yb1_kind.row_mid2;dec).
 destruct Ds as [Sp|Ns];[exact (lin3xz0_mid.spent_lawC n m b i Sp (fun E=>NG (or_intror (or_introl E))))|].
 apply lin3yb1_kind9.law9;[|exact Gn|exact Lt]. intros [G|[G|[G|[G|G]]]];[apply NG;left;exact G|apply NG;right;left;exact G|apply Ns;left;exact G|apply Ns;right;exact G|apply NG;right;right;exact G].
Qed.
End lin3yb1_line9.

Module lin3xz0_flag.
(* The row laws of the line for the flag lin3xz0_deep.carryV (a row carries up to 15 A = 352 X only).
   rowGapV k m i = lin3xy2_kind.rowRest, row_edge or carry_tied. lawV : every other untied row has its law; flagV : a flagged row is a carrying row. *)
Import lin3e221_loop.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation carryV := lin3xz0_deep.carryV.
Definition rowGapV (k m i:nat) : Prop := lin3xy2_kind.rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_ckind.carry_tied k m i.
Theorem lawV n m b i : 9<=level n -> i+5<=level n -> ~rowGapV (level n) m i -> (b=true -> ~lin3yb1_kind9.goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> lin3yb1_kindA.rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K9 _ NG Gn Lt.
 assert (Dc:{row_carry (level n) m i}+{~row_carry (level n) m i}).
 { unfold lin3yb1_kind.row_carry. destruct (lt_dec (lU (level n) m i) (lM (level n) m i)) as [A|A];[|right;tauto].
   destruct (Z_le_dec (lin3yb1_date.lP (level n) i (lU (level n) m i)) (lin3e9_unit.AP (lin3yb1_date.lSz (level n) i))) as [B|B];[|right;tauto].
   destruct (Nat.eq_dec (lin3yb1_date.sl (lU (level n) m i)) 3) as [C|C];[left;tauto|right;tauto]. }
 destruct Dc as [Rc|Nc].
 - apply lin3xz0_top.carry_all;[lia|exact Rc|intro E;apply NG;right;left;exact E].
 - rewrite (lin3xz0_top.carryV_same _ _ _ Nc). apply lin3yb1_line9.lawS;[|exact Gn|exact Lt].
   intros [G|[G|[G|[G|G]]]];[apply NG;left;exact G|apply NG;right;left;exact G|exact (Nc (proj1 G))|exact (Nc (proj1 G))|exact (Nc (proj1 G))].
Qed.
Theorem flagV k m i : carryV k m i=true -> row_carry k m i. Proof. intro C. exact (proj1 (lin3xz0_top.carryV_row k m i C)). Qed.
End lin3xz0_flag.

Module lin3xy9_plug.
(* The row two dates before its deadline, with the flag lin3xz0_deep.carryV.
   carry_all2 : lin3xz0_top.carry_far at deadline = date + 2, row three and up. two_lawV : lin3xy9_edge.two_law with carryV and without its premise
   ~carry_top. rowGapY k m i = lin3xy9_edge.restAt, belowGone (marker 0 spent over a carrying row), nearGap (deadline = date + 1, price < toll), row two
   unpaid within two dates, or carry_tied. lawY : every other untied row has its law. *)
Import Znumtheory Zpow_facts lin3b2_rle lin3e570_row lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free
 lin3e35_kap lin3xy2_tape lin3xy2_rows lin3xz0_mid.
Local Open Scope nat_scope.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation carryV := lin3xz0_deep.carryV.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation rowLaw := lin3yb1_kindA.rowLaw.
Local Notation goneAt := lin3yb1_kind9.goneAt.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Theorem carry_all2 n m b i : 7<=level n -> row_carry (level n) m i -> 1<=i -> lM (level n) m i=lU (level n) m i+2 -> rowLaw n m b (carryV (level n) m i) i.
Proof. intros K H I1 E. exact (lin3xz0_top.carry_far n m b i K H (or_intror (conj I1 E))). Qed.
Lemma carry_dec k m i : {row_carry k m i}+{~row_carry k m i}.
Proof.
 unfold lin3yb1_kind.row_carry. destruct (lt_dec (lU k m i) (lM k m i)) as [A|A];[|right;tauto]. destruct (Z_le_dec (lP k i (lU k m i)) (AP (lSz k i))) as [B|B];[|right;tauto].
 destruct (Nat.eq_dec (sl (lU k m i)) 3) as [C|C];[left;tauto|right;tauto].
Qed.
Theorem two_lawV n m b i : 7<=level n -> 1<=i -> lM (level n) m i=lU (level n) m i+2 -> ~lin3xy9_edge.restAt (level n) m i -> (b=true -> ~goneAt (level n) m i) -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K I1 E NR Gn. destruct (carry_dec (level n) m i) as [Rc|Nc];[exact (carry_all2 n m b i K Rc I1 E)|]. rewrite (lin3xz0_top.carryV_same _ _ _ Nc).
 apply lin3xy9_edge.two_law;[exact I1|exact E|exact NR| |exact Gn]. intro T. exact (Nc (proj1 T)).
Qed.
(* The cases of a row that lawY leaves out. *)
Definition belowGone (k m i:nat) : Prop := (exists j,i=S j /\ lin3yb1_ckind.carryN k m j=true) /\ goneAt k m i.
Definition nearGap (k m i:nat) : Prop := lin3xy9_far.nearRow (lU k m i) (lM k m i) (lP k i (lU k m i)) (tollL (lSz k i)).
Definition twoNear (k m i:nat) : Prop := i=0 /\ lU k m i<lM k m i<=lU k m i+2 /\ (lP k i (lU k m i)<tollL (lSz k i))%Z.
Definition rowGapY (k m i:nat) : Prop := lin3xy9_edge.restAt k m i \/ belowGone k m i \/ nearGap k m i \/ twoNear k m i \/ lin3yb1_ckind.carry_tied k m i.
Theorem lawY n m b i : 9<=level n -> i+5<=level n -> ~rowGapY (level n) m i -> (b=true -> ~goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K9 I5 NG Gn Lt. set (k:=level n) in *. assert (Tl:(AP (lSz k i)<tollL (lSz k i))%Z) by (apply lin3xy9_far.ap_toll;lia).
 destruct (Z_lt_ge_dec (lP k i (lU k m i)) (tollL (lSz k i))) as [Un|Pd].
 - destruct (Nat.eq_dec (S (lU k m i)) (lM k m i)) as [E1|E1];[exfalso;apply NG;do 2 right;left;exact (conj E1 Un)|].
   destruct (Nat.eq_dec (lM k m i) (lU k m i+2)) as [E2|E2].
   + destruct (Nat.eq_dec i 0) as [I0|I0];[exfalso;apply NG;do 3 right;left;unfold twoNear;split;[exact I0|split;[fold k in Lt;clear - Lt E2;lia|exact Un]]|].
     apply two_lawV;[clear - K9;fold k;lia|clear - I0;lia|exact E2| |exact Gn]. intro R. apply NG. left. exact R.
   + apply lin3xz0_flag.lawV;[exact K9|exact I5| |exact Gn|exact Lt]. intros [(Ms & [G|[G|(G1 & G2 & [G3|(G3 & G4)])]])|[(_ & _ & G)|G]].
     * fold k in G. lia.
     * apply NG. left. exact (conj Ms (or_introl G)).
     * apply NG. left. exact (conj Ms (or_intror (conj G1 (conj G2 G3)))).
     * apply NG. right. left. exact (conj G3 (conj Ms (conj G1 (conj G2 G4)))).
     * fold k in G. lia.
     * apply NG. do 4 right. exact G.
 - apply lin3xz0_flag.lawV;[exact K9|exact I5| |exact Gn|exact Lt]. fold k. intros [((_ & _ & G) & _)|[(_ & G & _)|((_ & G & _) & _)]];lia.
Qed.
End lin3xy9_plug.

Module lin3xz1_line.
(* The premises of the one-short row laws from the facts of a line row, at small dates too.
   line_premises : sizes, rectangle, rapid, lined up, compatible (all in lin3yb1_kindA.rowFacts) and lin3xy9_clock.readyAt k (S i) u give RegA, plainRow,
   0 <= dkap, readyRow d r (S i) u (S u) (with `durable`), the early prices, and clearOK at S u: every premise of the one-short records that is not a
   price, a window or adicAt. The early prices need no bound on the date. *)
Theorem line_premises k i d W xs u : 7<=k -> S i<=k -> lin3e41_tow.dlam d=lin3e39_inst.lamT (S i) -> lin3e41_tow.dkap d=lin3e39_inst.kapT k (S i) -> lin3e41_tow.dP d=lin3e38_lvl.PL k (S (S i)) ->
 lin3x17_row.rowRect d W xs (u-1) ((u-1)/2) -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d -> lin3e41_tow.dh d<=4*k+20 -> lin3xy9_clock.readyAt k (S i) u ->
 let r:=xs 0 in lin3e42_fast.RegA (lin3e41_tow.dP d) /\ lin3e725_tag.plainRow d r /\ (0<=lin3e41_tow.dkap d)%Z /\ lin3e729_row.readyRow d r (S i) u (S u) /\
 (forall a,1<=a<u -> lin3e722_price.earlyPrice (lin3e41_tow.dP d) (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S u).
Proof.
 intros K I El Ek Ep R Ra Li Co Dh Rd r. pose proof (lin3i37_row.rect_viable _ _ _ _ _ R) as Vi.
 assert (P4:lin3e41_tow.dP d mod 4=0) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall v,((lin3e41_tow.dlam d*v+lin3e41_tow.dkap d) mod 4=3)%Z) by (intro v;rewrite El,Ek;exact (lin3e735_plain.tier_residue k (S i) (PeanoNat.Nat.lt_le_incl _ _ K) v)).
 pose proof (conj Vi (conj P4 Rs):lin3e725_tag.plainRow d r) as Pl.
 pose proof (lin3i37_row.marked_age d r u (S i) (proj1 Vi) Co El (lin3xy9_clock.ready_age k (S i) u _ Dh Rd)) as Mk.
 split;[exact (proj1 (proj2 R))|]. split;[exact Pl|]. split;[rewrite Ek;exact (lin3e305_room.kap_all k (S i) ltac:(lia))|].
 split;[intros _;exact (conj Vi (conj El (conj Ra (conj (lin3i37_row.durable_marked d r u (proj1 Vi) (proj1 Li) Mk) (conj Li Mk)))))|]. split.
 - intros a A. assert (E:a<=u-1) by lia. exact (lin3i41_prices.rect_early d W xs _ _ R Rs P4 a (proj1 A) E (Nat.Div0.div_le_mono _ _ 2 E)).
 - exact (proj1 (lin3xy9_clock.ready_lean d r k (S i) (S u) K I Ep El Ek Pl Ra (lin3xy9_clock.ready_up k (S i) u (S u) ltac:(lia) Rd))).
Qed.
End lin3xz1_line.

Module lin3xz7_flag.
(* The line's row laws together, with the flag lin3xz0_deep.carryV.
   rowGapW k m i : what they leave: the row one short of its deadline (lin3xy9_plug.nearGap, twoNear; its laws are in lin3xz1_near), a flagged row under
   a tied one (carry_tied), and a last call m whose top row is dated before 49 (not topAt; this does not happen at m = rootM k, k >= 9). lawW : off
   rowGapW every row that is not tied has its law, visited once more too. *)
Import lin3e221_loop.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation row_miss := lin3yb1_kind.row_miss.
Local Notation carryV := lin3xz0_deep.carryV.
Local Notation carry_tied := lin3yb1_ckind.carry_tied.
Local Notation goneAt := lin3yb1_kind9.goneAt.
Local Notation rowLaw := lin3yb1_kindA.rowLaw.
Local Notation nearGap := lin3xy9_plug.nearGap.
Local Notation twoNear := lin3xy9_plug.twoNear.
Definition rowGapW (k m i:nat) : Prop := nearGap k m i \/ twoNear k m i \/ carry_tied k m i \/ ~lin3xz7_high.topAt k m.
Lemma miss_far k m i : row_miss k m i -> ~nearGap k m i -> ~twoNear k m i -> lin3xz7_high.farRow k m i.
Proof.
 intros (Lt & _ & Un) N1 N2. unfold lin3xy9_plug.nearGap,lin3xy9_far.nearRow in N1. unfold lin3xy9_plug.twoNear in N2.
 assert (A:lU k m i+2<=lM k m i) by (destruct (Nat.eq_dec (S (lU k m i)) (lM k m i)) as [E|E];[exfalso;exact (N1 (conj E Un))|lia]).
 split;[exact A|]. intro I0. destruct (le_lt_dec (lM k m i) (lU k m i+2)) as [L|L];[exfalso;exact (N2 (conj I0 (conj (conj Lt L) Un)))|exact L].
Qed.
Lemma miss_flag k m i : row_miss k m i -> carryV k m i=false.
Proof. intros (_ & Ov & _). destruct (carryV k m i) eqn:C;[exfalso|reflexivity]. destruct (proj1 (lin3xz0_top.carryV_row k m i C)) as (_ & Cap & _). lia. Qed.
Lemma miss_dec k m i : {row_miss k m i}+{~row_miss k m i}.
Proof.
 unfold lin3yb1_kind.row_miss. destruct (lt_dec (lU k m i) (lM k m i)) as [A|A];[|right;tauto]. destruct (Z_lt_dec (lin3e9_unit.AP (lSz k i)) (lP k i (lU k m i))) as [B|B];[|right;tauto].
 destruct (Z_lt_dec (lP k i (lU k m i)) (lin3e227_upper.tollL (lSz k i))) as [C|C];[left;tauto|right;tauto].
Qed.
Theorem lawW n m b i : 9<=level n -> i+5<=level n -> ~rowGapW (level n) m i -> lU (level n) m i<lM (level n) m i -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K I NG Lt. unfold rowGapW in NG. assert (Tp:lin3xz7_high.topAt (level n) m) by (unfold lin3xz7_high.topAt in *;lia).
 assert (OldW:((row_miss (level n) m i -> lU (level n) m i mod 2=0 -> False) /\ (row_miss (level n) m i -> (100*lP (level n) i (lU (level n) m i)<867*4^Z.of_nat (lSz (level n) i))%Z)) -> rowLaw n m b (carryV (level n) m i) i).
 { intros (Od & Lo). assert (Gn:~goneAt (level n) m i) by (intros (Ms & Ev & _);exact (Od Ms Ev)).
   apply lin3xy9_plug.lawY;[exact K|exact I| |intros _;exact Gn|exact Lt]. intros [(Ms & [H|(Ev & _)])|[(_ & G)|[G|[G|G]]]].
   - specialize (Lo Ms). pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz (level n) i)) ltac:(lia)). lia.
   - exact (Od Ms Ev).
   - exact (Gn G).
   - apply NG. left. exact G.
   - apply NG. right. left. exact G.
   - apply NG. do 2 right. left. exact G. }
 destruct (miss_dec (level n) m i) as [Ms|Nm];[|apply OldW;split;intro Ms;[intros _|exfalso];exact (Nm Ms)].
 assert (Fr:lin3xz7_high.farRow (level n) m i) by (apply miss_far;[exact Ms|tauto|tauto]).
 destruct (Z_lt_ge_dec (100*lP (level n) i (lU (level n) m i)) (867*4^Z.of_nat (lSz (level n) i))) as [Lo|Hi].
 - destruct (Nat.eq_dec (lU (level n) m i mod 2) 0) as [Ev|Od];[|apply OldW;split;[intros _ Ev;exact (Od Ev)|intros _;exact Lo]].
   rewrite (miss_flag _ _ _ Ms). exact (lin3xz7_band.band_law n m b i I Tp Fr Ms Ev Lo).
 - rewrite (miss_flag _ _ _ Ms). exact (lin3xz7_high.high_law n m b i I Tp Fr Ms (Z.ge_le _ _ Hi)).
Qed.
End lin3xz7_flag.

Module lin3yb1_lineT.
(* The line level from rows given as facts.
   rowsGood N : the rows as lin3xy2_step.rowsGivenM asks them, plain and (for a root of edge3) with row two visited once more. line_levelT : stepAt k, or
   a stop with Own k, for any Own with rowsGood N \/ Own (level N). line_restsT : the same for the rests of the endings. lin3yb7_step.offS proves
   rowsGood at every level. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation LinePass := lin3xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation rowsGivenM := lin3xy2_step.rowsGivenM.
Local Notation edge3 := lin3yb1_edge5.edge3.
Local Notation upn n := (upperP (level n)).
Local Notation rootC := lin3yb1_own.rootC.
Local Notation endsAt := lin3yb1_lineR.endsAt.
Definition rowsGood (N:nat) : Prop := (forall QE,lastTurnL (level N)<=QE<=6+lastTurnL (level N) -> rowsGivenM N (rootM (level N)) (rootS (level N)) QE (fun B B1=>B1=B) (fun _=>True)) /\ (forall QE,lastTurnL (level N)<=QE<=6+lastTurnL (level N) -> edge3 (level N) -> rowsGivenM N (rootM (level N)) (rootS (level N)) QE (lin3xy2_low.visitedMap (lin3e20_zone.Pnx (upperP (level N))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S (rootM (level N))))) (fun f=>f=lin3f27_link.FE)).
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Ro : rowsGood N.
Let rowsR := proj1 Ro.
Let bumpedR := proj2 Ro.
(* Any exit, any root. *)
Theorem behindT z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE))) ->
 stepFrom N.
Proof.
 intros EN Z1 Kz Hq Zq Ex Nf Win. assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_band N _ Kz K9) as (_ & _ & _ & B4 & B5 & _). pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (Q2:S QE<=2*upn N). { assert (Pu:upn N=8*P0K k+16) by (unfold upperP,lin3e20_zone.Pnx,PK;clear;lia). rewrite Pu. revert B4 B5 Hq. generalize (4^(5+S z)) (P0K k) (lastTurnL k). clear. intros. lia. }
 assert (Lt:rootS k<=QE) by lia. assert (Bs:2*(8*k+64)<=rootS k) by lia.
 destruct (lin3yb1_edgeM.root_any N _ Kz K9 K41 QE Lt Zq) as [(ex & h & Br & f & Se & RL)|E3].
 - refine (lin3yb1_stepM.step_ofE ex N z (rootM k) (rootS k) QE (5+QE) h Br f fr qe _ _ EN Z1 K9 K41 Lf Bs Lt Zq _ I Ex Nf (rowsR (5+QE) ltac:(lia)) _).
   + intros B B1 E. rewrite E. exact (RL B).
   + exact (lin3yb1_stepM.win_late N z (rootS k) h QE qe ex EN (proj1 (RL (fun X=>X))) Lt Q2 Se Win).
 - pose proof (bumpedR (5+QE) ltac:(lia) E3) as R. destruct E3 as (T3 & Np & L3).
   assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;(clear - Ec T3;lia)).
   assert (Cv:lin3x03_mid.cutDate (rootM k) 3=rootC k) by (unfold lin3x03_mid.cutDate;(clear - Ec T3;lia)).
   assert (Rt:lin3yb1_edge5.edgeR N (rootM k)) by exact (lin3yb1_edge5.edge_part N (rootM k) K7 ltac:(clear - Ec T3;lia) ltac:(clear - Er;lia) L3).
   assert (RL:forall M M1,lin3xy2_low.visitedMap (lin3e20_zone.Pnx (upperP k)) (lin3e570_row.rowIn (lin3e41_fin.d3K k 0 0 0) (@lin3h22_values.amountAt true k 0) (S (rootM k))) M M1 ->
     lin3yb1_stepM.rootLawE (lin3yb1_mlaw.slack N) N (rootM k) (rootS k) (2*rootM k+8) (fun X=>lin3e20_zone.trailRuns [lin3yb1_edge2.edgeGap N (rootM k)] X) (lin3f27_link.FE,3) M M1).
   { intros M M1 V. rewrite Es. exact (lin3yb1_edgeM.edge_lawM N (rootM k) M M1 K7 (lin3yb1_own.own_depth N _ Kz K9) Rt (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(clear - Cv H;lia)) V). }
   assert (Rd:lin3ya7_exit.readyAt N (rootS k) (2*rootM k+8)).
   { pose proof (lin3yb1_edge1.edge_root_ready N (rootM k) K7 (proj1 Rt)) as Rd. rewrite <-Es in Rd. unfold lin3ya7_exit.readyAt.
     assert (Mk1:lin3e259_index.markerAt 2 (rootS k)=2*rootM k+8) by (rewrite Es;unfold lin3x03_mid.cutDate,lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);clear;lia). rewrite <-Mk1. exact Rd. }
   assert (Se:lin3yb1_mlaw.slack N<=3*upn N+10) by (unfold lin3yb1_mlaw.slack;clear;lia).
   exact (lin3yb1_stepM.step_ofE (lin3yb1_mlaw.slack N) N z (rootM k) (rootS k) QE (5+QE) _ _ _ fr qe _ _ EN Z1 K9 K41 Lf Bs Lt Zq RL eq_refl Ex Nf R (lin3yb1_stepM.win_late N z (rootS k) _ QE qe _ EN Rd Lt Q2 Se Win)).
Qed.
Theorem four_endsT : LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> stepFrom N.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. assert (Lt:rootS k<Q) by lia.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (behindT z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) _). intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - refine (behindT z (S Q) _ _ EN Z1 Kz ltac:(lia) V (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) _). intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - refine (behindT z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
 - destruct (lin3xx2_rest.lean_exit N K9 LS) as (Ex & _). refine (behindT z Q _ _ EN Z1 Kz ltac:(lia) Zq Ex ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Section Join.
Variable Own : nat->Prop.
Hypothesis Off : forall N,9<=level N -> level N mod 4=1 -> rowsGood N \/ Own (level N).
Lemma ends_atT k : 9<=k -> k mod 4=1 -> endsAt k -> stepFrom (k-4) \/ (endsAt k /\ Own k).
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E.
 destruct (Off (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41)) as [R|G];[left|right;rewrite E in G;exact (conj H G)].
 exact (four_endsT (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) R H).
Qed.
Theorem line_restsT k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>endsAt j /\ Own j) k.
Proof. intros K9 K41. pose proof (ends_atT k K9 K41) as F. unfold endsAt in F at 1. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
Theorem line_levelT k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ (endsAt k /\ Own k).
Proof.
 intros K9 K41. pose proof (lin3ya5_stops.line_off _ k K9 K41 (line_restsT k K9 K41)) as C.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ (endsAt k /\ Own k)).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3ya5_stops.lean_kind;rewrite E;assumption).
   destruct (ends_atT k K9 K41 ltac:(unfold endsAt;tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
End Join.
(* The rows from row laws *)

Lemma slot_four u : 9<=u -> lin3yb1_date.sl u=3 -> u mod 4=0.
Proof.
 unfold lin3yb1_date.sl. intros U9 H. pose proof (Nat.div_mod_eq (u-9) 4) as E. rewrite H in E. replace u with ((3+(u-9)/4)*4) by lia. apply Nat.Div0.mod_mul.
Qed.
End lin3yb1_lineT.

Module lin3yb9_near.
(* A row of the line one short of its deadline (S u = D), from its rectangle. The laws over any row are those of lin3xz1_near; here are the premises for
   a line deck, and the form that the list of rows of the line asks.
   nearRowGives cy d r h u v S0 nx : a pass (cy = false: passM; cy = true: from one visit of the row above), raiseM (one visit more, no date before the
   deadline asked), the walk at D = S u with exit nx false, the walk at S D with exit nx true, marker 0 saved or spent.
   slot_links : a slot read from FE or KV (front f) and from F1 (front f1) gives the walks with nx = nearNx f f1. carry_pass, carry_links : the carrying
   row, date 0 mod 4 and 15 A <= 352 X. near_kind : any unpaid price. The date enters by lin3xy9_clock.readyAt and lin3xz5_price.farAt only. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e716_turn lin3i38_kept
 lin3e716_rear lin3e318_three lin3i36_visit lin3e551_read lin3e594_prefix lin3e570_quiet lin3xy2_tape lin3xy2_rows lin3e570_row.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation front := lin3f27_link.front.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation tm := lin3r_rules.tm.
Definition nearNx (f f1:front) : bool->front->front := fun b fr=>if b then f else lin3xz1_walk.edgeF f f1 fr.
(* what a list of rows consumes, from the row's date on *)
Definition carryPassM (d:ldat) (r:Z) (h u:nat) v (S0:list run->list run) : Prop := forall A R0 t c w T',visitsV (dP d) (rowIn d r) (S u) A -> overV A d r R0 h t c ->
 lin3e672_lean.walks (Pnx (dP d)) (lin3e570_ready.childClock d r h) [] (runsZ (Pnx (dP d)) t R0) w T' ->
 exists T post dst,c -[tm]->* dst /\ A T (S u) post dst /\ runsZ (dP d) post T=runM d r u (S u) v (Some S0) (runsZ (Pnx (dP d)) w T').
Definition nearRowGives (cy:bool) (d:ldat) (r:Z) (h u:nat) v (S0:list run->list run) (nx:bool->front->front) : Prop :=
 (cy=false -> passM d r h u (S u) v (Some S0)) /\ (cy=true -> carryPassM d r h u v S0) /\ raiseM d r u (S u) v (Some S0) /\ linkM false d r u (S u) (S u) v (Some S0) (nx false) /\
 (((valueAt d r (S u) 0<=AP (dP d))%Z \/ spentMark d r (S u)) -> linkM true d r u (S u) (S (S u)) v (Some S0) (nx true)) /\ (cy=true -> forall b fr,nx b fr<>FV).
Lemma even4 x : x mod 4=0 -> x mod 2=0.
Proof. intro M. pose proof (Nat.div_mod_eq x 4). replace x with (2*(x/4)*2) by lia. apply Nat.Div0.mod_mul. Qed.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Hypothesis K : 9<=ka.
Hypothesis I : i+5<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Q : q<=3.
Hypothesis Rdy : lin3xy9_clock.readyAt ka (S i) u.
Hypothesis Far : lin3xz5_price.farAt ka i u.
Hypothesis U13 : 13<=u.
Hypothesis money : (dM d<y)%Z.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Viab := lin3xy2_lean.Vi d W xs h q R.
Let Rg := lin3xy2_lean.RA d W xs h q R.
Let Szs := lin3xy2_lean.sizes d W xs h q R.
Let Prem : lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r (S i) u (S u) /\ (forall a,1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S u).
Proof.
 refine (lin3xz1_line.line_premises ka i d W xs u K7 ltac:(clear - I;lia) El Ek Ep _ Ra Li Co Dh Rdy). replace (u-1) with (8+4*h+q) by (unfold thirdDate;clear;lia). exact R.
Qed.
Lemma Plain : lin3e725_tag.plainRow d r. Proof. exact (proj1 (proj2 Prem)). Qed.
Lemma ready : lin3e729_row.readyRow d r (S i) u (S u). Proof. exact (proj1 (proj2 (proj2 (proj2 Prem)))). Qed.
Lemma marked : lin3e695_turn.markedFrom d r u. Proof. destruct (ready (Nat.lt_succ_diag_r u)) as (_ & _ & _ & _ & _ & Mk). exact Mk. Qed.
Lemma durable : lin3e665_align.durable d r u. Proof. destruct (ready (Nat.lt_succ_diag_r u)) as (_ & _ & _ & Du & _). exact Du. Qed.
Lemma clear_up : lin3f56_lean.clearOK d r (S u). Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 Prem))))). Qed.
Lemma early1 a : 1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a). Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 Prem)))) a). Qed.
Lemma kap1 : (0<=dkap d)%Z. Proof. exact (proj1 (proj2 (proj2 Prem))). Qed.
Lemma sizes1 : 976<=P /\ (AP P=8*X-3*Z.of_nat P-12)%Z /\ (3*tollL P=32*X-9*Z.of_nat P-20)%Z /\ (65536*(Z.of_nat P+2)<X)%Z /\ (AP P<tollL P)%Z.
Proof.
 destruct Szs as (A & B & C). pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as T. split;[exact C|]. split;[exact A|]. split;[exact T|]. split;[exact B|]. clear - A B T. lia.
Qed.
Lemma keeps a : lin3e716_iter.canKeep d r (S u+a) (lin3e716_iter.savedCount d r (S u) (u/2) a).
Proof. exact (lin3e766_growth.restart_visits d r (S i) u Viab El Ra durable marked money a). Qed.
Lemma wind : lin3xu2_seed.windowed P (dh d) y.
Proof.
 pose proof (marked u (u/2) (le_n _) (le_n _)) as A. change (valueAt d r u (u/2)) with y in A. rewrite Fh,Fc in A.
 pose proof (lin3xw4_res.row_windowed ka i y (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia) A) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia)),<-Ep in H. exact H.
Qed.
Lemma scales : 2<=dh d /\ 3*dh d+4<=P.
Proof. pose proof (lin3xw4_row.row_scale ka i (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia)) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia)),<-Ep in H. exact H. Qed.
(* From a slot to the row *)
Definition visits1 (Sl:list run->list run) : Prop := forall A T z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) (S u) A -> A T u z c -> lin3e729_caller.returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (afterPasses d r (S u) (u/2) (S u) (Sl T)) (S u) [] dst.
Lemma pass_near v S0 : visits1 S0 -> passM d r h u (S u) v (Some S0).
Proof.
 intros Vs A T0 t c V O. pose proof V as (F & Flat & Walk).
 pose proof (flexible_over A d r F T0 h t c (runsZ (Pnx (dP d)) t T0) [] O eq_refl) as (z & Ov & Start).
 set (R1:=runsZ (Pnx (dP d)) t T0) in *. destruct Ov as (Pz & Ez & Et).
 destruct (risesK d r (thirdDate h) _ z q false 0 Q (lin3xy1_one.fund_rect d r W xs h q _ R (lin3xy1_orbit.half2 _ _) eq_refl Q) Pz Ez) as (w & Act & Pw & Tw & Vw).
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R1 u w c1).
 { destruct q as [|q0].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|]. rewrite Nat.add_0_r. exact Start.
   - destruct (Flat R1 (thirdDate h) z c (S q0) false 0 w ltac:(clear;lia) ltac:(clear;lia) Start Act) as (c1 & Run & Nx).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Nx]. }
 destruct Mid as (c1 & Run1 & Start1).
 assert (Vis:visible w=returnFields d r u) by (rewrite (lin3i49_form.ret_cut d r h q ltac:(clear - Q;lia));exact Vw).
 rewrite Et in Tw. assert (Rt:lin3e729_caller.returnedRow d r u w []) by exact (conj Pw (conj Vis Tw)).
 destruct (Vs A R1 w c1 F Walk Start1 Rt) as (dst & Run2 & End). exists (afterPasses d r (S u) (u/2) (S u) (S0 R1)),(@nil lev),dst.
 split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact End|reflexivity].
Qed.
Lemma raise_near v S0 : (y<tollL P)%Z -> raiseM d r u (S u) v (Some S0).
Proof.
 intros Cheap T. exists (@nil lev),(afterPasses d r (S u) (u/2) (S (S u)) (S0 T)). split;[|reflexivity].
 apply (lin3e771_walk.next_pass d r (S u) (u/2) (S u) (S0 T) Viab Ra Li (le_n _)).
 - destruct (lin3e664_prefix.usable d r u Viab) as (M & Good & _). destruct (lt_dec (wideMarker d r u) (u/2)) as [A|A].
   + exfalso. exact (proj1 (Z.lt_nge _ _) Cheap (proj1 (lin3e695_edge.first_iff d r u Viab Ra) (or_introl A))).
   + replace (u/2) with (wideMarker d r u) by (clear - M A;lia). exact Good.
 - exact keeps.
Qed.
Hypothesis I2 : 2<=i.
Hypothesis Fee : u mod 4=0 -> (Z.of_nat ka+Z.of_nat i+6<=2^Z.of_nat (S i)*Z.of_nat (S (u-3)-S (u-3)/2))%Z.
Lemma positive1 : (0<=y)%Z.
Proof. pose proof (Nat.Div0.mul_div_le u 2) as A. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 Viab))))) (lin3e669_align.floor_value d r u (u/2) Viab ltac:(clear - A;lia))). Qed.
Lemma fund a : a<u -> rowFund d r a.
Proof. intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|]. apply Nat.Div0.div_le_mono. clear - Ha. lia. Qed.
Lemma stop1 : lin3e647_price.priceStop d r (S u) u.
Proof. split;[clear;lia|]. split;[right;exact money|]. intros a A. exact (proj2 (lin3e570_block.price_bounds d r a (fund a A))). Qed.
Theorem row_train : (15*chargeAt P y<=352*X)%Z -> lin3e774_inside.trainPrice d y.
Proof.
 intro Ch. split;[exact positive1|]. split;[exact Ch|]. intro Mi. pose proof (marked u (u/2) (le_n _) (le_n _)) as Dg. change (valueAt d r u (u/2)) with y in Dg.
 pose proof Fh as F1'. pose proof Fc as F2'. pose proof (lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia)) as Sz. rewrite <-Ep in Sz. rewrite F1',F2' in Dg. rewrite F1'. rewrite <-Sz in Mi|-*.
 clear Ch. revert Dg Mi. generalize y. intros y0 Dg Mi. pose proof I2 as G2. pose proof I as G5. clear - G2 G5 Dg Mi K7. destruct i as [|[|i0]];[exfalso;lia|exfalso;lia|].
 destruct (lin3e645_wide.all_width ka i0 (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
 exact (lin3xu8_good.profile_good ka i0 _ ltac:(lia) ltac:(lia) ltac:(lia) Dg Mi).
Qed.
Theorem line_prem : lin3xz1_near.nearPrem d r u (S i) (lin3xz3_adic.floorR ka i) (lin3xz4_num.fr ka i).
Proof.
 split;[exact Rg|exact Plain|exact kap1|exact ready|exact U13|exact stop1|exact early1|exact clear_up|exact scales|exact wind| |exact (lin3xz5_price.deck_under ka i d r u K7 I (proj1 Viab) El Ek Ep Far)|rewrite Ep;exact (lin3xz5_price.line_floor ka i K7 I)|exact row_train|].
 - split;[unfold lin3xz3_adic.floorR;pose proof Dh as A;clear - A;lia|exact (lin3xz5_adic.deck_adicAt ka i d r K7 I (proj1 Viab) El Ek Ep u Far)].
 - intro E. pose proof (lin3xz6_cell.band _ _ _ _ E) as (B1 & B2). pose proof E as (_ & _ & _ & _ & _ & M4 & _). refine (lin3xz6_cell.cell_apart ka i d r u (S i) (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia) El Ek Ep (lin3xz6_cell.cell_one _ _ _ _ E) _ B1 B2).
   replace (thirdDate (lin3e565_tail.thirdLength u)) with (u-3) by (pose proof U13 as U0;pose proof (lin3xi2_spent.date40 _ M4 ltac:(clear - U0;lia)) as Q0;clear - Q0;lia). exact (Fee M4).
Qed.
Hypothesis Tl : (y<tollL P)%Z.
Theorem slot_links S0 f f1 : lin3e725_tag.pricesFit d r (S u) (u/2) -> lin3xz1_near.nearReads P S0 f f1 -> forall v,raiseM d r u (S u) v (Some S0) /\ linkM false d r u (S u) (S u) v (Some S0) (nearNx f f1 false) /\
 (((valueAt d r (S u) 0<=AP P)%Z \/ spentMark d r (S u)) -> linkM true d r u (S u) (S (S u)) v (Some S0) (nearNx f f1 true)).
Proof.
 intros Tg Rd v. pose proof U13 as U0. split;[exact (raise_near v S0 Tl)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R0'). exact (proj1 (lin3xz1_near.near_walk _ _ _ _ _ _ line_prem S0 f f1 mg fr lo hi Tg Rd R0 R0' (lin3xy2_lean.floor_low d mg lo L1)) L2).
 - intros Mk mg fr lo hi Mg Nf _ L1 L2. destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R0'). refine (proj2 (lin3xz1_near.near_walk _ _ _ _ _ _ line_prem S0 f f1 mg fr lo hi Tg Rd R0 R0' (lin3xy2_lean.floor_low d mg lo L1)) _ (Nf eq_refl) L2).
   destruct Mk as [Sv|Sp];[left;exact (lin3xy2_lean.mark_pos d xs (S (S u)) ltac:(clear - U0;lia) Sv)|right;exact Sp].
Qed.
(* ---- the carrying row: date 0 mod 4, 15 A <= 352 X; one visit of the row above *)
Section Carry.
Hypothesis M4 : u mod 4=0.
Hypothesis Ch : (15*chargeAt P y<=352*X)%Z.
Hypothesis Cap : (y<=AP P)%Z.
Local Notation g := (lin3e570_slots.feeAt d r (thirdDate h)).
Local Notation x := (thirdDate h+3).
Local Notation bT := (rowPrice d r (S (thirdDate h))).
Local Notation cT := (rowPrice d r (S (S (thirdDate h)))).
Local Notation NN := (2*S (dP d)+2).
Lemma q3 : q=3. Proof. pose proof M4 as M. pose proof Q as Q0. unfold thirdDate in M. clear - M Q0. pose proof (Nat.div_mod_eq (9+4*h+q) 4). lia. Qed.
Lemma h_is : lin3e565_tail.thirdLength u=h.
Proof. pose proof q3 as E. unfold lin3e565_tail.thirdLength,thirdDate. rewrite E. clear. symmetry. apply (Nat.div_unique _ _ _ 3);lia. Qed.
Lemma ready_room : (forall j,j<=h -> lin3e566_stream.rowReady d r j) /\ (0<=lin3e230_cost.thirdGap P (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)))%Z.
Proof.
 pose proof q3 as E. pose proof (lin3e768_prior.date_three h:thirdDate h=lin3e566_core.localDate (S h)) as Tl0. pose proof positive1 as P0. rewrite E in P0.
 assert (Gp:forall j,j<=h -> lin3e583_block.routePaid d r j).
 { intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);[clear - Hj;lia|]. pose proof E as E'. rewrite E'. replace (8+4*h+3) with (1+(5+2*h)*2) by (clear;lia). rewrite Nat.div_add by discriminate. clear - Hj. change (1/2) with 0. lia. }
 destruct (lin3yb1_bare.extend_route d r h Rg (Gp h (le_n _)) ltac:(intros j Hj;apply fund;rewrite E,Tl0;clear - Hj;lia) ltac:(rewrite <-Tl0;exact P0)) as (A & B).
 rewrite <-Tl0 in B. split;[|exact B]. intros j Hj. destruct (Nat.eq_dec j h) as [->|N];[exact A|]. exact (lin3e583_block.route_ready d r j Rg (Gp j Hj) (Gp (S j) ltac:(clear - Hj N;lia))).
Qed.
Lemma lam2 : (2<=dlam d)%Z. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma mass_u v a : a<=v -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) v a) (valueAt d r v a).
Proof.
 intro A. pose proof (lin3i43_cut.mass_at d r v a (proj1 R) A) as V. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 R))))) 0 (Nat.le_0_l _)) as B. change (Z.of_nat 0) with 0%Z in B. rewrite Z.pow_0_r in B.
 unfold lin3h32_line.massG in *. rewrite Z.mul_1_l in B. rewrite B in V. exact V.
Qed.
Lemma slot_ready : lin3e769_ready.slotReady P y g.
Proof.
 pose proof q3 as E. pose proof sizes1 as (Big & _ & _ & Sp & _). pose proof Ch as C. unfold lin3e772_index.chargeAt in C. pose proof positive1 as P0.
 pose proof (early1 (S (thirdDate h)) ltac:(rewrite E;clear;lia)) as (B0 & B1 & _). pose proof (early1 (S (S (thirdDate h))) ltac:(rewrite E;clear;lia)) as (C0 & C1 & _).
 assert (Ord:(bT<=y)%Z).
 { change (valueAt d r (S (thirdDate h)) (S (thirdDate h)/2)<=valueAt d r u (u/2))%Z. apply (lin3e573_order.mark_order d r _ _ u (u/2) (proj1 Viab) (proj1 (proj2 (proj2 Viab))));
   [apply Nat.Div0.div_le_upper_bound;clear;lia|apply Nat.Div0.div_le_upper_bound;clear;lia|rewrite E;clear;lia|apply Nat.Div0.div_le_mono;rewrite E;clear;lia]. }
 assert (Hb:lin3e229_hit.hitValue P y (Z.of_N g)=lin3e229_hit.hitY P bT cT y).
 { unfold lin3e570_slots.feeAt. rewrite (lin3e271_full.train_price d _ _ (proj1 R) B0 C0). exact (lin3e229_hit.hit_closed _ _ _ _ (proj1 Rg)). }
 pose proof (lin3x93_route.hit_bandE P bT cT y (proj1 Rg) B0 B1 C0 C1 Ord C) as Hr.
 destruct Hr as (H1 & H2). unfold lin3e769_ready.slotReady. rewrite Hb.
 assert (Mb:lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) bT).
 { change bT with (valueAt d r (S (thirdDate h)) (S (thirdDate h)/2)). replace (S (thirdDate h)/2) with (5+2*h) by (unfold thirdDate;apply (Nat.div_unique _ 2 _ 0);clear;lia). replace (S (thirdDate h)) with (10+4*h) by (unfold thirdDate;clear;lia). apply mass_u. clear. lia. }
 assert (Mc:lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) cT).
 { change cT with (valueAt d r (S (S (thirdDate h))) (S (S (thirdDate h))/2)). replace (S (S (thirdDate h))/2) with (5+2*h) by (unfold thirdDate;apply (Nat.div_unique _ 2 _ 1);clear;lia). replace (S (S (thirdDate h))) with (S (10+4*h)) by (unfold thirdDate;clear;lia). apply mass_u. clear. lia. }
 assert (Y0:(0<=lin3e229_hit.hitY P bT cT y)%Z) by (clear - H1;lia).
 destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) (10+4*h) (5+2*h) bT cT y ltac:(clear;lia) Mb Mc Y0) as (a & j & t & Wn).
 apply (lin3xx7_slot.all_edge _ a j t _ Y0);[|exact Wn]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat NN) ltac:(lia) ltac:(lia)) as N0. clear - H2 N0. lia.
Qed.
Lemma pass_once : lin3yb1_carry.passOnce d r u h.
Proof.
 pose proof q3 as E. pose proof ready_room as (Rr & Rm). exists (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)). split.
 - rewrite <-(lin3i49_form.ret_cut d r h 3 (le_n _)). pose proof (lin3e768_prior.phase_three d r x) as Pt. assert (Tx:lin3e565_tail.thirdLength x=h) by (pose proof h_is as Hh;rewrite E in Hh;exact Hh). cbv zeta in Pt. rewrite Tx in Pt. exact (Pt eq_refl).
 - split;[exact (row_train Ch)|]. split;[exact Tl|]. split;[exact slot_ready|]. split;[exact Rm|]. rewrite E. exact (lin3yb1_bare.sent_gen d r h lam2 Rr).
Qed.
Definition carrySlot : list run->list run := lin3e20_zone.trailRuns [lin3e768_pass.backGap P y g].
(* what the extra visit of the row above (from its runs at its own deadline) is worth: a pass of this row *)
Definition carryPass : Prop := forall A R0 t c w T',visitsV P (rowIn d r) (S u) A -> overV A d r R0 h t c -> lin3e672_lean.walks (Pnx P) (lin3e570_ready.childClock d r h) [] (runsZ (Pnx P) t R0) w T' ->
 exists T post dst,c -[tm]->* dst /\ A T (S u) post dst /\ runsZ P post T=runM d r u (S u) (lin3yb1_carry.bareOf d r u h) (Some carrySlot) (runsZ (Pnx P) w T').
Theorem carry_pass : carryPass.
Proof.
 intros A R0 t c w T' V O Child. pose proof V as (F & Flat & Walk). destruct O as (z & (Pz & Ez & Et) & Start). pose proof q3 as E.
 destruct (risesK d r (thirdDate h) _ z q false 0 Q (fun v Hv=>fund v (proj2 Hv)) Pz Ez) as (w1 & Act & Pw & Tw & Vw).
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R0 u w1 c1).
 { destruct (Flat R0 (thirdDate h) z c q false 0 w1 ltac:(clear;lia) ltac:(rewrite E;clear;lia) Start Act) as (c1 & Run & Nx). exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Nx]. }
 destruct Mid as (c1 & Run1 & Start1). destruct pass_once as (gf & Efs & Band & Lt & Check & Room & Sent). rewrite <-Sent in Child.
 assert (Child2:lin3e672_lean.walks (Pnx P) (lin3e525_tick.further P y g gf) [] (runsZ (Pnx P) (List.tl w1) R0) w T') by (rewrite Tw,Et;exact Child).
 assert (Vq:visible w1=lin3i38_kept.cutFields d r h 3) by (rewrite <-E;exact Vw).
 pose proof (even4 u M4) as Ev.
 destruct (lin3yb1_carry.carry_visit d r u h w1 R0 w T' gf _ Viab Ra durable marked ltac:(pose proof U13 as U0;clear - U0;lia) Ev Band Lt Check Room Pw (eq_trans Vq Efs) Child2) as (w2 & Act2 & Kp2).
 destruct (Walk R0 u _ _ _ _ (Nat.lt_succ_diag_r u) Start1 Act2) as (c2 & Run2 & Start2). exists T',w2,c2.
 split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact Start2|]. pose proof (proj2 Kp2) as Rk. rewrite Rk. rewrite (lin3xf4_cut.half_even u Ev). unfold runM,lin3e766_roll.afterPasses. cbn [fromM slotM]. rewrite Nat.sub_diag. reflexivity.
Qed.
Theorem carry_links : let v:=lin3yb1_carry.bareOf d r u h in raiseM d r u (S u) v (Some carrySlot) /\ linkM false d r u (S u) (S u) v (Some carrySlot) (nearNx FE F1 false) /\
 (((valueAt d r (S u) 0<=AP P)%Z \/ spentMark d r (S u)) -> linkM true d r u (S u) (S (S u)) v (Some carrySlot) (nearNx FE F1 true)).
Proof.
 cbv zeta. pose proof (lin3xz1_near.carry_read _ _ _ _ _ _ line_prem Tl Cap M4 Ch) as Rd. rewrite h_is in Rd.
 exact (slot_links carrySlot FE F1 (lin3xz1_plain.tags_half d r u (S i) (lin3xz1_near.low_plain _ _ _ _ _ _ line_prem Tl Cap)) Rd _).
Qed.
Lemma carry_exit b fr : nearNx FE F1 b fr<>FV. Proof. destruct b,fr;discriminate. Qed.
End Carry.
(* All together: cy flags the carrying rows *)
Theorem near_kind cy : (cy=true <-> u mod 4=0 /\ (15*chargeAt P y<=352*X)%Z) -> exists v S0 nx,nearRowGives cy d r h u v S0 nx.
Proof.
 intro F. destruct cy.
 - destruct (proj1 F eq_refl) as (M4 & Ch). assert (Cap:(y<=AP P)%Z) by (pose proof sizes1 as (_ & A & _ & B & _);pose proof Ch as C;unfold lin3e772_index.chargeAt in C;clear - A B C;lia).
   destruct (carry_links M4 Ch Cap) as (A & B & C). exists (lin3yb1_carry.bareOf d r u h),carrySlot,(nearNx FE F1).
   split;[discriminate|]. split;[intros _;exact (carry_pass M4 Ch)|]. split;[exact A|]. split;[exact B|]. split;[exact C|]. intros _ b fr. exact (carry_exit b fr).
 - destruct (lin3xz1_near.near_row _ _ _ _ _ _ line_prem Tl) as [(S0 & f & f1 & Vs & Tg & _ & Rd)|(_ & C)];[|exfalso;discriminate (proj2 F C)].
   exists (returnFields d r u),S0,(nearNx f f1). destruct (slot_links S0 f f1 Tg Rd (returnFields d r u)) as (B & C & D). split;[intros _;exact (pass_near _ S0 Vs)|]. split;[discriminate|]. split;[exact B|]. split;[exact C|]. split;[exact D|discriminate].
Qed.
End One.
End lin3yb9_near.

Module lin3yb9_line.
(* The one-short unpaid rows of the line.
   lineDeck k i d W xs u : what lin3yb1_kindA.rowFacts says of the deck, with dM d <= the ceiling of the row (row_ceil: true for the decks of the line).
   near_any : every row with S u = D and price < toll, i >= 2, has lin3yb9_near.nearRowGives, cy = lin3xz0_deep.carryV (date 0 mod 4 and 15 A <= 352 X).
   near_root : the same at the line's own root, for every row. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e716_turn lin3i38_kept
 lin3e716_rear lin3e318_three lin3i36_visit lin3e551_read lin3e594_prefix lin3e570_quiet lin3xy2_tape lin3xy2_rows lin3e570_row.
Local Open Scope nat_scope.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation carryV := lin3xz0_deep.carryV.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation nearRowGives := lin3yb9_near.nearRowGives.
Definition lineDeck (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (u:nat) : Prop :=
 (dlam d=lamT (S i) /\ dkap d=kapT k (S i) /\ dP d=PL k (S (S i))) /\ lin3x17_row.rowRect d W xs (8+4*thirdLength u+sl u) ((8+4*thirdLength u+sl u)/2) /\
 (lin3e318_three.rapid d /\ lin3e695_drop.linedUp d /\ lin3e579_class.compatible d) /\ dh d<=4*k+20 /\ (lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) (xs 0)=W /\ (16336*W=lin3w11_mass.massR k i)%Z) /\
 (dh d=dh (rD k i) /\ dc d=dc (rD k i)) /\ (dM d<=lCeil k i)%Z.
(* the money of the line's decks *)
Lemma row_ceil n j : (dM (lin3i31_tower.dscG (level n) j)<=lCeil (level n) (S j))%Z.
Proof.
 destruct j as [|j].
 - apply Z.le_refl.
 - rewrite (lin3xt3_lorbit.row_profile (level n) j). apply Z.le_refl.
Qed.
Theorem carry_true k m i : 9<=lU k m i -> carryV k m i=true -> lU k m i mod 4=0 /\ (15*chargeAt (lSz k i) (lP k i (lU k m i))<=352*4^Z.of_nat (lSz k i))%Z.
Proof.
 intros U9 H. destruct (andb_prop _ _ H) as (A & B). apply Z.leb_le in B. split;[|exact B].
 pose proof (proj2 (proj2 (lin3xz0_top.carryL_row k m i A))) as Sl. exact (lin3yb1_lineT.slot_four _ U9 Sl).
Qed.
Theorem carry_flag k m i : 9<=lU k m i -> S (lU k m i)=lM k m i -> 7<=k -> (lP k i (lU k m i)<tollL (lSz k i))%Z -> lU k m i mod 4=0 -> (15*chargeAt (lSz k i) (lP k i (lU k m i))<=352*4^Z.of_nat (lSz k i))%Z -> carryV k m i=true.
Proof.
 intros U9 Eu K Lo M4 Ch. unfold lin3xz0_deep.carryV,lin3xy2_kind.carryL,lin3xy2_kind.missN,lin3yb1_ckind.carryN,lin3yb1_ckind.tieN,lin3yb1_ckind.paidN.
 rewrite (proj2 (Nat.eqb_neq _ _) (ltac:(lia):lU k m i<>lM k m i)),(proj2 (Z.leb_gt _ _) Lo),(proj2 (Z.leb_le _ _) Ch).
 assert (Sl:sl (lU k m i)=3) by (unfold lin3yb1_date.sl;pose proof (Nat.div_mod_eq (lU k m i) 4);pose proof (Nat.div_mod_eq (lU k m i-9) 4);pose proof (Nat.mod_upper_bound (lU k m i-9) 4 ltac:(lia));lia).
 rewrite Sl. assert (Cp:(lP k i (lU k m i)<=AP (lSz k i))%Z).
 { pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as A. pose proof (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i (PeanoNat.Nat.lt_le_incl _ _ K))) as B. unfold lin3yb1_date.lSz in *. unfold lin3e772_index.chargeAt in Ch. clear - A B Ch. lia. }
 rewrite (proj2 (Z.ltb_ge _ _) Cp). reflexivity.
Qed.
(* the date of the fee of a cell, u - 3 *)
Lemma fee_date k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> (Z.of_nat k+Z.of_nat i+6<=2^Z.of_nat (S i)*Z.of_nat (S (lU k m i-3)-S (lU k m i-3)/2))%Z.
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as F. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as Fo. set (u:=lU k m i) in *.
 assert (D1:22*4^(k-5-i)<=S (u-3)-S (u-3)/2) by (pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));pose proof (Nat.div_mod_eq (S (u-3)) 2);lia).
 set (a:=k-5-i) in *. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (proj1 (Nat2Z.inj_le _ _) D1)]].
 assert (E1:(Z.of_nat i+1<=2^Z.of_nat i)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat i) ltac:(lia) ltac:(lia));lia).
 assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+i) by lia.
 rewrite Nat2Z.inj_mul,Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (E4:(2^Z.of_nat i*1<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
(* the price of the deck is the price of the line *)
Lemma deck_price k i d W xs u : lineDeck k i d W xs u -> rowPrice d (xs 0) u=lP k i u.
Proof.
 intros ((El & Ek & _) & R & _ & _ & (Bw & Ma) & _). change (valueAt d (xs 0) u (u/2)=lP k i u). exact (lin3yb1_rect.value_is k i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)).
Qed.
(* Every one-short unpaid row *)
Theorem near_any n m i d W xs : let k:=level n in let u:=lU k m i in 9<=k -> 2<=i -> i+5<=k -> 49<=lU k m (k-5) -> S u=lM k m i -> (lP k i u<tollL (lSz k i))%Z -> lineDeck k i d W xs u ->
 exists v S0 nx,nearRowGives (carryV k m i) d (xs 0) (thirdLength u) u v S0 nx.
Proof.
 intros k u K I2 I T Eu Lo D. pose proof (deck_price k i d W xs u D) as Pr. pose proof D as ((El & Ek & Ep) & R & (Ra & Li & Co) & Dh & _ & (Fh & Fc) & Mo).
 assert (Sz:dP d=lSz k i) by exact Ep.
 pose proof (lin3yb1_date.low_top k m T i I) as F. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as Fo. assert (U13:13<=u) by (unfold u;pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));lia).
 destruct (lin3yb1_date.split_date u ltac:(lia)) as (Es & Q). change (lin3yb1_date.sl u) with (sl u) in Es,Q.
 pose proof (lin3xy9_clock.line_ready k m i ltac:(lia) I T:lin3xy9_clock.readyAt k (S i) u) as Rdy. pose proof (lin3xz5_price.date_far k m i ltac:(lia) I T:lin3xz5_price.farAt k i u) as Far. pose proof (fee_date k m i ltac:(lia) I T) as Fee. fold u in Fee.
 assert (Mny0:(dM d<rowPrice d (xs 0%nat) u)%Z).
 { rewrite Pr. destruct (proj1 (proj2 (lin3yb1_date.date_line k m i))) as [E|E];[fold u in E;exfalso;lia|]. fold u in E. exact (Z.le_lt_trans _ _ _ Mo E). }
 assert (Flag:carryV k m i=true <-> u mod 4=0 /\ (15*chargeAt (dP d) (rowPrice d (xs 0%nat) u)<=352*4^Z.of_nat (dP d))%Z).
 { rewrite Pr,Sz. split;[intro H;exact (carry_true k m i ltac:(fold u;lia) H)|]. intros (M4 & Ch). apply (carry_flag k m i);fold u;[lia|lia|lia|exact Lo|exact M4|exact Ch]. }
 set (r0:=xs 0) in *. set (h:=thirdLength u) in *. set (q:=sl u) in *. rewrite <-Pr,<-Sz in Lo. clearbody h q u. subst u.
 exact (lin3yb9_near.near_kind n i d W xs h q K I El Ek Ep R Ra Li Co Dh Fh Fc Q Rdy Far U13 Mny0 I2 (fun _=>Fee) Lo _ Flag).
Qed.
(* At the line's own root: no premise on a date *)
Theorem near_root n i d W xs : let k:=level n in let m:=rootM k in let u:=lU k m i in 9<=k -> i+5<=k -> S u=lM k m i -> (lP k i u<tollL (lSz k i))%Z -> lineDeck k i d W xs u ->
 exists v S0 nx,nearRowGives (carryV k m i) d (xs 0) (thirdLength u) u v S0 nx.
Proof.
 intros k m u K I Eu Lo D. destruct (lin3xy9_far.near_rows k i K I Eu Lo) as (I3 & _).
 exact (near_any n m i d W xs K ltac:(lia) I (lin3xz5_up.date49 k (k-5) K ltac:(lia)) Eu Lo D).
Qed.

(* The facts of a row of the line give the deck. *)
Lemma facts_deck n m i d W xs pm : lin3yb1_kindA.rowFacts n m i d W xs pm -> (dM d<=lCeil (level n) i)%Z -> lineDeck (level n) i d W xs (lU (level n) m i).
Proof.
 unfold lin3yb1_kindA.rowFacts,lineDeck. cbv zeta. intros (_ & A & B & C & (D & _) & E & _ & _ & _ & _ & _ & F & _) G. repeat (split;[assumption|]). exact G.
Qed.
End lin3yb9_line.

Module lin3yb1_kindN.
(* The rows of the line from row laws, a row may be one date before its deadline, carrying or not.
   rowGivesW, rowLawW : what the rows i >= 1 owe: a pass (passM, or lin3yb1_rowsN.passC for a carrying row), raiseM, and the walk with its exit front per case.   No endBM, no keepM: they are asked of row two only (rowLawN), by the root.
   rowLawW is given rowFacts and the money bound dM d <= lCeil (lin3yb9_line.row_ceil).   law_weak : rowLawN gives rowLawW, i >= 1.   near_law : lin3yb9_near.nearRowGives gives rowGivesW.
   kind_rowN : every row from its law; a tied row above a carrying one by lin3yb1_kindT.raised.   Main: rows_ofN, bumped_ofN -> lin3xy2_step.rowsGivenM. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap lin3b2_rle
 lin3xy2_tape lin3xy2_rows lin3xy2_step.
Local Open Scope nat_scope.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation front := lin3f27_link.front.
Local Notation rear := (option (list run->list run)).
Local Notation rowFacts := lin3yb1_kindA.rowFacts.
Local Notation roomR := lin3yb1_kindA.roomR.
Local Notation markR := lin3yb1_kindA.markR.
Local Notation choose := lin3yb1_kindA.choose.
Local Notation carryT := lin3yb1_kindT.carryT.
Local Notation rowLawN := lin3yb1_kindT.rowLawN.
Local Notation linkM := lin3xy2_rows.linkM.
Local Notation passC := lin3yb1_rowsN.passC.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition rowGivesW (b cy:bool) (d:ldat) (r:Z) (u D h t:nat) (v:lin3e257_budget.fields) (o:rear) (nx:bool->front->front) : Prop :=
 (if cy then passC d r h t D v o else passM d r h t D v o) /\ raiseM d r t D v o /\ (b=false -> roomR d r t D -> linkM false d r t D D v o (nx false)) /\
 (b=true -> markR d r D -> roomR d r t (S D) -> linkM true d r t D (S D) v o (nx true)) /\ u<=t<=D /\ (cy=true -> forall fr,nx b fr<>FV).
Definition rowLawW (n m:nat) (b cy:bool) (i:nat) : Prop := forall d W xs,rowFacts n m i d W xs (lM (level n) m i) -> (dM d<=lCeil (level n) i)%Z ->
 exists t v o nx,rowGivesW b cy d (xs 0) (lU (level n) m i) (lM (level n) m i) (thirdLength (lU (level n) m i)) t v o nx.
(* the laws of a kept rear are such laws *)
Theorem law_weak n m b cy i : rowLawN n m b cy i -> rowLawW n m b cy i.
Proof.
 intros H d W xs F _. destruct (H d W xs _ F) as (t & v & o & nx & A & B & C & E & T & G). exists t,v,o,nx.
 split;[unfold endBM in A;destruct cy;[destruct A as (A & ->);exact (lin3yb1_rowsN.pass_end _ _ _ _ _ _ A)|exact (end_passM _ _ _ _ _ _ _ A)]|].
 split;[exact (lin3yb1_tied.keep_raise _ _ _ _ _ _ B)|]. split;[exact C|]. split;[exact E|]. split;[lia|exact G].
Qed.
(* one date before the deadline *)
Theorem near_law b cy d r h u D v S0 nx : S u=D -> lin3yb9_near.nearRowGives cy d r h u v S0 nx -> rowGivesW b cy d r u D h u v (Some S0) nx.
Proof.
 intros <- (A & B & C & E & F & G). split;[destruct cy;[exact (B eq_refl)|exact (A eq_refl)]|]. split;[exact C|]. split;[intros _ _;exact E|]. split;[intros _ Mk _;exact (F Mk)|].
 split;[lia|]. intros H fr. exact (G H b fr).
Qed.
Section Kind.
Variables (n m c:nat) (cy:nat->bool).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Hypothesis Ti : rowTies M c Hf qf.
(* The row kinds *)
Hypothesis Law0 : rowLawN n m false (cy 0) 0.
Hypothesis Law : forall j,S j+5<=ka -> U (S j)<D (S j) -> rowLawW n m (cy j) (cy (S j)) (S j).
Hypothesis Cy : forall i,i+5<=ka -> cy i=true -> carryT n m i.
Hypothesis Mx : forall j,c<=j<=M -> U (S j)=D (S j).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3xy1_kind.Two n m c K Lim Tp NT CM.
Let Rect := lin3xy1_kind.Rect n m c K Lf Lim Tp NT CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let row_dt := lin3yb1_kind.row_dt n m K Tp.
Let row_mj := lin3yb1_kind.row_mj n m.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Let EMk := lin3yb1_kind.EM n K.
Let facts_row := lin3yb1_kindA.facts_row n m c K Lf Lim Tp NT CM.
Let cc_is := lin3yb1_kindT.cc_is n m c cy K Tp NT CM Cy.
Let carry_over := lin3yb1_kindT.carry_over n m c cy K Tp NT CM Cy Mx.
Let raised := lin3yb1_kindT.raised n m c cy K Lf Lim Tp NT CM Cy Mx.
Let front_top := lin3yb1_kindT.front_topT n m c cy K Tp NT CM Cy.
Let facts_two := lin3yb1_kindA.facts_two n m c K Lim Tp NT CM.
Let Sl : lin3yb7_ready.rowSlots q2 qf := lin3yb7_ready.line_slots ka m.
Let Lm : ka<=16*m+43.
Proof. pose proof (proj1 (lin3yb1_date.hf_two ka m K Tp)) as A. pose proof (proj1 Ch) as B. unfold dt2,lin3e565_seed.thirdDate in B. clear - A B. lia. Qed.
Local Notation ccA := (lin3yb1_kindT.ccA n cy).
Lemma under_is j : j<=M -> lin3yb1_rowsN.under (cy 0) ccA j=cy j. Proof. exact (lin3yb1_kindT.under_is n m c cy K Tp NT CM Cy j). Qed.
(* One row, tied or not *)
Local Notation kindT := (nat*lin3e257_budget.fields*rear*(front->front))%type.
Definition goodRow (j:nat) (a:kindT) : Prop := let '(t,v,o,f):=a in
 (j<=c -> if ccA j then passC (ds j) (bT j) (Hf j) t (Mj j) v o else passM (ds j) (bT j) (Hf j) t (Mj j) v o) /\
 (roomR (ds j) (bT j) t (lin3yb1_rowsN.DD h2x Hf (cy 0) ccA j) -> linkM (lin3yb1_rowsN.under (cy 0) ccA j) (ds j) (bT j) t (Mj j) (lin3yb1_rowsN.DD h2x Hf (cy 0) ccA j) v o f) /\ dt Hf qf j<=t<=Mj j /\
 (c<j -> (t=dt Hf qf j /\ v=cutFields (ds j) (bT j) (Hf j) (qf j)) /\ o=None) /\
 (lin3yb1_rowsN.under (cy 0) ccA j=true -> raiseM (ds j) (bT j) t (Mj j) v o) /\ (ccA j=true -> forall fr,f fr<>FV).
Theorem kind_rowN j : j<=M -> exists a:kindT,goodRow j a /\ (U (S j)=D (S j) -> snd a=(if cy j then (fun _:front=>lin3x12_guard.cutFront (qf j)) else lin3x20_guard.tieFront3 (qf j))).
Proof.
 intro J. pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. pose proof (lin3yb1_date.date_dead ka m (S j)) as Dd. pose proof (lin3i27_grow.baseT_low n d2 ds j) as E0.
 unfold goodRow,lin3yb1_rowsN.DD. rewrite (under_is j J),(cc_is j J). destruct (Nat.eq_dec (U (S j)) (D (S j))) as [Tb|Nt].
 - assert (Eq:dt Hf qf j=Mj j) by (rewrite Edt,Emj;exact Tb).
   assert (Cs:cy (S j)=false) by (destruct (cy (S j)) eqn:C;[exfalso;destruct (le_lt_dec (S j+5) ka) as [H|H];[destruct (Cy (S j) H C) as (_ & L & _);(clear - K7 L Tb;lia)|(clear - H J K7;lia)]|reflexivity]).
   destruct (cy j) eqn:Cj.
   { destruct (raised j J Cj Tb) as (_ & Jc & Rs & Lk). exists (dt Hf qf j,cutFields (ds j) (bT j) (Hf j) (qf j),@None (list run->list run),(fun _:front=>lin3x12_guard.cutFront (qf j))). cbn [snd]. split;[|intros _;reflexivity]. rewrite Cs.
     split;[intros _;exact (pass_plain _ _ _ _ _ _ (proj1 (lin3xy1_orbit.kind_tie n M h2x q2 c Hf qf K Sl Rect j J Eq) Jc))|]. split;[exact Lk|]. split;[(clear - Eq;lia)|]. split;[intro H;exfalso;lia|]. split;[intros _;exact Rs|discriminate]. }
   exists (dt Hf qf j,cutFields (ds j) (bT j) (Hf j) (qf j),@None (list run->list run),lin3x20_guard.tieFront3 (qf j)). cbn [snd]. split;[|intros _;reflexivity]. rewrite Cs.
   pose proof (lin3xy1_orbit.kind_tie n M h2x q2 c Hf qf K Sl Rect j J Eq) as (A & B).
   split;[intro Jc;exact (pass_plain _ _ _ _ _ _ (A Jc))|]. split;[|split;[lia|split;[intros _;split;[split;reflexivity|reflexivity]|split;discriminate]]].
   intro Rm. apply link_plain;[|exact Rm]. intros mg fr Mg _ _. destruct (B mg fr (conj Mg (Z.le_refl _))) as [G|G];[left|right;left];exact G.
 - assert (Lt:U (S j)<D (S j)) by lia.
   assert (Jc:j<=c).
   { destruct (le_lt_dec j c) as [H|H];[exact H|exfalso]. destruct j as [|j'];[(clear - H Lt Nt;lia)|]. pose proof (proj1 Ti j' ltac:(lia)) as T1. cbn [lin3ex6u_y01h_rows.Mf] in Emj. clear - Edt Emj K7 Lt Nt T1;lia. }
   destruct (Law j ltac:(clear - CM Jc K7 Lt Nt;lia) Lt _ _ _ (facts_row j J Lt) (lin3yb9_line.row_ceil n j)) as (t & v & o & nx & A & B & C & E & T & F). change (xs j 0) with (xs j 0) in *. rewrite <-E0 in A,B,C,E.
   exists (t,v,o,nx (cy j)). cbn [snd]. split;[|intro H;contradiction]. rewrite Emj.
   split;[intros _;exact A|]. split.
   { destruct (cy j) eqn:Cj;[|exact (C eq_refl)]. exact (E eq_refl (proj1 (proj2 (proj2 (Cy j ltac:(clear - CM Jc K7 Lt Nt;lia) Cj))))). }
   split;[rewrite Edt;(clear - T;lia)|]. split;[intro;(clear - H Jc;lia)|]. split;[intros _;exact B|exact F].
Qed.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>(Z.of_nat (Mj j)+1)%Z).
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
(* All kinds at once; b: row two is visited once more by the root *)
Lemma all_kindsN b : rowLawN n m b (cy 0) 0 -> exists u2 v2 o2 f2 uu vv oo ff,
 lin3yb1_rowsN.twoKind n m h2x q2 u2 v2 (cy 0) o2 f2 /\ (b=false -> linkM false d2 amK u2 (S m) (S m) v2 o2 f2) /\ keepM d2 amK u2 m o2 /\ (b=true -> markR d2 amK (S m) -> linkM true d2 amK u2 (S m) (S (S m)) v2 o2 f2) /\
 (forall j,j<=M -> lin3yb1_rowsN.rowKind n h2x c Hf qf uu vv (cy 0) ccA oo j (ff j)) /\ forall f0:front,lin3xg2_free.lastG ff 0 (S M) (f2 f0:front)=lin3f27_link.F1.
Proof.
 intro L0. destruct (L0 _ _ _ _ facts_two) as (u2 & v2 & o2 & nx & A & B & C & E & T & F).
 destruct (choose ((0:nat),cutFields d2 amK 0 0,@None (list run->list run),fun f:front=>f) _ M kind_rowN) as (g & G).
 set (uu:=fun j=>fst (fst (fst (g j)))). set (vv:=fun j=>snd (fst (fst (g j)))). set (oo:=fun j=>snd (fst (g j))). set (ff:=fun j=>snd (g j)).
 assert (G1:forall j,j<=M -> goodRow j (uu j,vv j,oo j,ff j)).
 { intros j J. pose proof (proj1 (G j J)) as H. unfold uu,vv,oo,ff. destruct (g j) as (((t & v) & o) & f). exact H. }
 pose proof two_dt as Edt. assert (Ed:D 0=S m) by reflexivity.
 assert (Dt:dt2 h2x q2<=u2<m) by (destruct B as (B1 & _);destruct o2;cbn [fromM] in B1;(clear - B1 K7 T two_dt;lia)).
 assert (Dr:forall j,j<=M -> dt Hf qf j<=uu j<=Mj j) by (intros j J;exact (proj1 (proj2 (proj2 (G1 j J))))).
 pose proof (fun mm=>lin3xy2_win.win_two n M m h2x q2 Hf qf u2 uu K EMk Dt Dr CR QE Late Gz mm) as W2.
 pose proof (fun j mm=>lin3xy2_win.win_row n M m h2x q2 Hf qf u2 uu K EMk Dt Dr CR QE Late Gz j mm) as W1.
 exists u2. exists v2. exists o2. exists (nx b). exists uu. exists vv. exists oo. exists ff. rewrite Ed in C,E.
 split;[exact (conj A (conj Dt F))|]. split;[intro Eb;rewrite Eb;apply (C Eb);exact (W2 (S m) ltac:(clear - Dt;lia))|]. split;[exact B|]. split;[intros Eb Mk;rewrite Eb;exact (E Eb Mk (W2 (S (S m)) ltac:(clear - Dt;lia)))|]. split.
 - intros j J. pose proof (G1 j J) as (H1 & H2 & H3). split;[exact H1|]. split;[|exact H3]. apply H2. apply (W1 j _ J). pose proof (Dr j J). unfold lin3yb1_rowsN.DD. destruct (lin3yb1_rowsN.under (cy 0) ccA j);(clear - H uu;lia).
 - apply front_top. intros j J. exact (proj2 (G j J)).
Qed.
(* The rows of the line, each with its law. *)
Theorem rows_ofN : rowsGivenM n m CR QE (fun B B1=>B1=B) (fun _=>True).
Proof.
 destruct (all_kindsN false Law0) as (u2 & v2 & o2 & f2 & uu & vv & oo & ff & T2 & L2 & _ & _ & Kd & Fr).
 exact (lin3yb1_rowsN.rows_givenM n M m h2x q2 c Hf qf u2 v2 uu vv (cy 0) ccA o2 oo K EMk Lf Lim Room Ch Sl Lm Ti Rect Two f2 ff carry_over T2 Kd CR QE Late Gz Fr (L2 eq_refl)).
Qed.
(* The same when the root visits row two once more. *)
Theorem bumped_ofN : rowLawN n m true (cy 0) 0 -> markR d2 amK (S m) ->
 rowsGivenM n m CR QE (lin3xy2_low.visitedMap (Pnx (upperP ka)) (lin3e570_row.rowIn (lin3e41_fin.d3K ka 0 0 0) amK (S m))) (fun f=>f=FE).
Proof.
 intros L0 Mk. destruct (all_kindsN true L0) as (u2 & v2 & o2 & f2 & uu & vv & oo & ff & T2 & _ & Go & L2 & Kd & Fr).
 exact (lin3yb1_rowsN.rows_bumpedM n M m h2x q2 c Hf qf u2 v2 uu vv (cy 0) ccA o2 oo K EMk Lf Lim Room Ch Sl Lm Ti Rect Two f2 ff carry_over T2 Kd CR QE Late Gz Fr Go (L2 eq_refl Mk)).
Qed.
End Kind.
End lin3yb1_kindN.

Module lin3yb1_line13.
(* An unpaid row priced at most AP one date before its deadline is in lin3xy9_plug.nearGap. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Notation AP := lin3e9_unit.AP.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Opaque lin3h68_root.rootDateL.
Lemma near_under k m i : (lin3yb1_date.lP k i (lU k m i)<=AP (lin3yb1_date.lSz k i))%Z -> 7<=k -> S (lU k m i)=lM k m i -> lin3xy9_plug.nearGap k m i.
Proof. intros C K E. split;[exact E|]. pose proof (lin3xy9_far.ap_toll k i ltac:(lia)). lia. Qed.
End lin3yb1_line13.

Module lin3yb1_lineN.
(* All rows of the line from row laws that allow a row one date before its deadline.
   good_ofN : row two owes rowLawN (and once more under edge3), the rows above it only lin3yb1_kindN.rowLawW; together they give lin3yb1_lineT.rowsGood.
   offNN : the same at the line's own last call, for a carry flag fl whose rows are row_carry (lin3yb7_date.cut_above). *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootX := lin3yb1_root.rootX.
Local Opaque lin3h68_root.rootDateL.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation edge3 := lin3yb1_edge5.edge3.
Theorem good_ofN N : 9<=level N -> level N mod 4=1 -> let k:=level N in let m:=rootM k in
 lin3yb1_date.topDatesL k m /\ lin3yb1_date.lU k m 0<m -> forall cy:nat->bool,
 lin3yb1_kindT.rowLawN N m false (cy 0) 0 ->
 (forall j,S j+5<=k -> lin3yb1_date.lU k m (S j)<lin3yb1_date.lM k m (S j) -> lin3yb1_kindN.rowLawW N m (cy j) (cy (S j)) (S j)) ->
 (forall i,i+5<=k -> cy i=true -> lin3yb1_kindT.carryT N m i) -> (edge3 k -> lin3yb1_kindT.rowLawN N m true (cy 0) 0) -> lin3yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 k m (Tp & NT) cy L1 Lw Cy L0. unfold m,k in *. clear m k. destruct (lin3yb7_date.cut_above (level N) (rootM (level N)) K9 Tp) as (c & CM & Mx & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 assert (Lim:forall q,q<=4*rootM (level N)+11 -> @lin3h17_e546_gate.rootLimit true (level N) q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 split;intros QE Hq.
 - exact (lin3yb1_kindN.rows_ofN N (rootM (level N)) c cy K9 (lin3yb1_own.own_open N K9) Lim Tp NT CM Ti L1 Lw Cy Mx
    (rootS (level N)) QE ltac:(lia) (lin3yb1_grow5.grow_own6 N _ (rootS (level N)) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia))).
 - intro E3. specialize (L0 E3). destruct E3 as (T3 & _ & L3).
   assert (X15:(rootX (level N)<=15*X (level N))%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP (level N))) ltac:(lia));unfold lin3e772_index.chargeAt in L3;lia).
   exact (lin3yb1_kindN.bumped_ofN N (rootM (level N)) c cy K9 (lin3yb1_own.own_open N K9) Lim Tp NT CM Ti Lw Cy Mx
    (rootS (level N)) QE ltac:(lia) (lin3yb1_grow5.grow_own6 N _ (rootS (level N)) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) L0
    (lin3xy1_kind2.four_two N (rootM (level N)) c K9 Lim Tp NT CM ltac:(lia) X15)).
Qed.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem offNN (fl:nat->bool) : 9<=k -> k mod 4=1 -> (forall i,fl i=true -> lin3yb1_kind.row_carry k (rootM k) i) ->
 lin3yb1_kindT.rowLawN N (rootM k) false (fl 0) 0 -> (lin3yb1_edge5.edge3 k -> lin3yb1_kindT.rowLawN N (rootM k) true (fl 0) 0) ->
 (forall j,S j+5<=k -> lU k (rootM k) (S j)<lM k (rootM k) (S j) -> lin3yb1_kindN.rowLawW N (rootM k) (fl j) (fl (S j)) (S j)) ->
 lin3yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 FlagG L1 L2 Lw. set (m:=rootM k) in *. pose proof (lin3xy9_top.top_line k K9 : lin3yb1_date.topDatesL k m) as Tp.
 assert (NT:lU k m 0<m) by (pose proof (lin3xy9_far.two_far k K9) as T;change (lM k (rootM k) 0) with (S m) in T;fold m in T;lia).
 destruct (lin3yb7_date.cut_index_free k m K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold m in Ec.
 assert (Lim:forall q,q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 apply (good_ofN N K9 K41 (conj Tp NT) fl).
 - exact L1.
 - exact Lw.
 - intros i I C. pose proof (FlagG _ C) as (Lt & Cap & Sl). fold m. pose proof (lin3yb1_date.low49 k m K9 Tp i I) as L49.
   assert (I6:S i+5<=k).
   { destruct (Nat.eq_dec i (k-5)) as [E|N0];[exfalso|lia]. pose proof Tp as (_ & _ & _ & _ & E5 & M5). rewrite E in Lt. lia. }
   unfold lin3yb1_kindT.carryT. cbv zeta. split;[exact I6|]. split;[exact Lt|].
   split;[exact (lin3xz0_carry.mark_row N m c K9 (lin3yb1_own.own_open N K9) Lim Tp NT CM i ltac:(lia) Sl Cap)|].
   intro E. exact (lin3xz5_up.tie_pays k m i ltac:(lia) L49 (lin3yb1_lineT.slot_four (lU k m i) ltac:(lia) Sl) Lt E).
 - exact L2.
Qed.
End Off.
End lin3yb1_lineN.

Module lin3yb7_line.
(* The law of every untied row of the line that is not one date before its deadline (lawD). rowGapD : the rows left out: one date before the deadline
   (lin3xy9_plug.nearGap, twoNear), or a last call m whose top row is dated before 49. lin3yb7_step adds the laws of the first; the second does not
   happen at m = rootM k, k >= 9. *)
Import lin3e41_tow lin3e221_loop lin3ex6u_base lin3yb1_cover.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Definition rowGapD (k m i:nat) : Prop := lin3xy9_plug.nearGap k m i \/ lin3xy9_plug.twoNear k m i \/ ~lin3xz7_high.topAt k m.
Theorem lawD n m b i : 9<=level n -> i+5<=level n -> ~rowGapD (level n) m i -> lU (level n) m i<lM (level n) m i -> lin3yb1_kindA.rowLaw n m b (lin3xz0_deep.carryV (level n) m i) i.
Proof.
 intros K9 I NG Lt. assert (K7:7<=level n) by lia.
 assert (Dc:{lin3yb1_kind.row_carry (level n) m i}+{~lin3yb1_kind.row_carry (level n) m i}) by (unfold lin3yb1_kind.row_carry;dec).
 destruct Dc as [Rc|Nc].
 - pose proof Rc as (_ & Cap & _). destruct (le_lt_dec (lM (level n) m i) (lU (level n) m i+2)) as [E|E].
   + destruct (Nat.eq_dec (S (lU (level n) m i)) (lM (level n) m i)) as [E1|E1];[exfalso;apply NG;left;exact (lin3yb1_line13.near_under _ _ _ Cap K7 E1)|].
     destruct (Nat.eq_dec i 0) as [I0|I0].
     * exfalso. apply NG. right. left. split;[exact I0|]. split;[exact (conj Lt E)|]. pose proof (lin3xy9_far.ap_toll (level n) i ltac:(lia)). lia.
     * apply lin3xy9_plug.carry_all2;[exact K7|exact Rc|lia|lia].
   + apply lin3xz0_top.carry_all;[exact K7|exact Rc|]. intros (_ & _ & G). lia.
 - apply lin3xz7_flag.lawW;[exact K9|exact I| |exact Lt]. intros [G|[G|[(G & _)|G]]];[apply NG;left;exact G|apply NG;right;left;exact G|exact (Nc G)|apply NG;do 2 right;exact G].
Qed.
End lin3yb7_line.

Module lin3yb7_step.
(* Every line level steps. line_step : 9 <= k -> k mod 4 = 1 -> lin3ex1_levels.stepAt k.
   law_all : the law of every untied row above row two: lin3yb7_line.lawD, and one date before the deadline lin3yb9_line.near_root. offS : the rows of
   the line from them (lin3yb1_lineN.offNN); the tied row above a carrying one is listed (lin3yb7_date.cut_above). *)
Import lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base lin3yb1_cover.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation carryV := lin3xz0_deep.carryV.
Lemma law_off n b i : let k:=level n in let m:=rootM k in 9<=k -> i+5<=k -> lU k m i<lM k m i -> ~lin3xy9_plug.nearGap k m i -> lin3yb1_kindT.rowLawN n m b (carryV k m i) i.
Proof.
 intros k m K9 I Lt Nn. apply lin3yb1_kindT.law_front. apply lin3yb7_line.lawD;[exact K9|exact I| |exact Lt].
 intros [G|[(E & G & _)|G]];[exact (Nn G)| |exact (G (lin3xz7_high.top_root k K9))].
 subst i. pose proof (lin3xy9_far.two_far k K9). fold k m in G. unfold m in G. lia.
Qed.
Lemma near_none k : 9<=k -> ~lin3xy9_plug.nearGap k (rootM k) 0.
Proof. intros K9 (E & P). pose proof (lin3xy9_far.near_rows k 0 K9 ltac:(lia) E P) as (A & _). lia. Qed.
Theorem law_all n b j : let k:=level n in let m:=rootM k in 9<=k -> S j+5<=k -> lU k m (S j)<lM k m (S j) -> lin3yb1_kindN.rowLawW n m b (carryV k m (S j)) (S j).
Proof.
 intros k m K9 I Lt.
 assert (Dn:{lin3xy9_plug.nearGap k m (S j)}+{~lin3xy9_plug.nearGap k m (S j)}) by (unfold lin3xy9_plug.nearGap,lin3xy9_far.nearRow;apply dec_and;[apply Nat.eq_dec|apply Z_lt_dec]).
 destruct Dn as [(E & P)|Nn].
 - intros d W xs F Mo. destruct (lin3yb9_line.near_root n (S j) d W xs K9 I E P (lin3yb9_line.facts_deck n m (S j) d W xs _ F Mo)) as (v & S0 & nx & G).
   exists (lU k m (S j)),v,(Some S0),nx. exact (lin3yb1_kindN.near_law b _ _ _ _ _ _ _ _ _ E G).
 - exact (lin3yb1_kindN.law_weak n m b _ (S j) (law_off n b (S j) K9 I Lt Nn)).
Qed.
Theorem offS N : let k:=level N in 9<=k -> k mod 4=1 -> lin3yb1_lineT.rowsGood N.
Proof.
 intros k K9 K41. assert (Lt:lU k (rootM k) 0<lM k (rootM k) 0) by (pose proof (lin3xy9_far.two_far k K9);lia).
 apply (lin3yb1_lineN.offNN N (carryV k (rootM k)) K9 K41).
 - exact (lin3xz0_flag.flagV k (rootM k)).
 - exact (law_off N false 0 K9 ltac:(lia) Lt (near_none k K9)).
 - intros _. exact (law_off N true 0 K9 ltac:(lia) Lt (near_none k K9)).
 - intros j I L. exact (law_all N _ j K9 I L).
Qed.
(* The line level. *)
Theorem line_step k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k.
Proof.
 intros K9 K41. destruct (lin3yb1_lineT.line_levelT (fun _=>False) (fun N A B=>or_introl (offS N A B)) k K9 K41) as [S|(_ & [])]. exact S.
Qed.
End lin3yb7_step.
