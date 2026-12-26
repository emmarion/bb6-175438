(* lin3yb7_w_xy9_edge (stage lin3xy9), written by work/lin3xy9/gen_edge.py: THE ROW WHOSE DEADLINE IS TWO DATES AFTER ITS OWN (lM = lU + 2, row three and up), AS lin3yb7_w_yb1_kindA.rowLaw, AT EVERY PRICE.
   lean_any2 : lin3yb7_w_xy2_kind.lean_any (a missed row, rear Some) asking only room for one more visit, S u < pm; its date clause in rowRest was a bound of the proof.
   restAt    : what stays of rowRest without the date clause.   two_law : row law with the carry flag carryL, off restAt and carry_top (and off goneAt when the row is visited once more).
   edge_law  : the case price <= AP of it, off carry_top only.   Spent rows by lin3yb7_w_xz0_high.high_kind / lin3yb7_w_xz0_mid.middle_good: neither row_high2, row_mid2 nor carry_mid is excluded.
   Row two is not here (its pass ends at m = D - 1): it is never that near, lin3xy9_far.two_far.   Date + 1 = deadline is not here: it has no law.   No level, no step bound. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_yb1_one lin3yb1_kind2 lin3yb1_crows lin3yb1_carry lin3yb7_w_yb1_bare lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3exv_edge lin3xs6_z_xk4_kind lin3e786_good lin3e774_third lin3h32_line lin3h36_four lin3h30_ladder.

From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
From L3 Require lin3yb7_w_xy1_ckind lin3xy2_low.
From L3 Require lin3xw4_row lin3xw4b_row lin3xv9_deep lin3xu2_core lin3yb7_w_xy2_win lin3yb7_w_xy2_lean lin3xu0_row lin3xg2_orbit lin3e437_six.
From L3 Require Import lin3b2_rle lin3xy2_tape lin3yb7_w_xy2_rows lin3xy2_step.
Local Open Scope nat_scope.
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
Local Notation carryEnd := lin3yb1_carry.carryEnd.
Local Notation bareOf := lin3yb1_carry.bareOf.
Local Notation dueOf := lin3xt3_lcut.dueOf.
Local Notation FE := lin3f27_link.FE.
Local Notation lX := lin3yb1_date.lX.
Local Notation row_carry := lin3yb1_kind.row_carry.
From L3 Require lin3yb7_w_yb1_ckind lin3yb7_w_xy1_kind lin3yb7_w_xy1_kind2 lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb7_w_xy1_crows.
Local Notation tallAt := lin3yb7_w_yb1_ckind.tallAt.
Local Notation carry_top := lin3yb7_w_yb1_ckind.carry_top.
Local Notation carry_mid := lin3yb7_w_yb1_ckind.carry_mid.
Local Notation carry_tied := lin3yb7_w_yb1_ckind.carry_tied.
Local Notation carry_tall := lin3yb7_w_yb1_ckind.carry_tall.
Local Notation carryGap := lin3yb7_w_yb1_ckind.carryGap.
Local Notation rowGapC := lin3yb7_w_yb1_ckind.rowGapC.
Local Notation next_mark := lin3yb7_w_yb1_ckind.next_mark.
Local Notation paidN := lin3yb7_w_yb1_ckind.paidN.
Local Notation tieN := lin3yb7_w_yb1_ckind.tieN.
Local Notation carryN := lin3yb7_w_yb1_ckind.carryN.
Local Notation dateN := lin3yb7_w_yb1_ckind.dateN.
Local Notation wordN := lin3yb7_w_yb1_ckind.wordN.
Local Notation frontN := lin3yb7_w_yb1_ckind.frontN.
Local Notation two_names := lin3yb7_w_yb1_ckind.two_names.
Local Notation last_split := lin3yb7_w_yb1_ckind.last_split.
Local Open Scope nat_scope.
Local Notation rowGrow := lin3f27_link.rowGrow.
From L3 Require lin3yb7_w_xy2_kind.
Local Notation FV := lin3f27_link.FV.
Local Notation front := lin3f27_link.front.
Local Notation rear := (option (list run->list run)).
From L3 Require lin3yb7_w_yb1_ckind6 lin3yb7_w_yb1_kindA.
From L3 Require Import lin3yb7_w_yb1_kindA.
Local Notation rowRest := lin3yb7_w_xy2_kind.rowRest.
Local Notation missN := lin3yb7_w_xy2_kind.missN.
Local Notation carryL := lin3yb7_w_xy2_kind.carryL.
Local Notation carryG6 := lin3yb7_w_yb1_ckind6.carryGap.
From L3 Require lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_spare lin3yb7_w_xy9_two lin3yb7_w_xz0_mid lin3yb7_w_xz0_high.
Local Notation goneAt := lin3yb7_w_yb1_kind9.goneAt.
Local Notation rest_strip := lin3yb7_w_xy2_kind.rest_strip.
Local Notation miss_true := lin3yb7_w_xy2_kind.miss_true.
(* what is left of the missed rows once the date is off the list: rowRest without its date clause and without the row below *)
Definition restAt (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i /\ ((1066*4^Z.of_nat (lSz k i)<100*lP k i (lU k m i))%Z \/
 lU k m i mod 2=0 /\ (100*lP k i (lU k m i)<867*4^Z.of_nat (lSz k i))%Z /\ rest_strip k m i).
Theorem rest_in k m i : restAt k m i -> rowRest k m i.
Proof. unfold restAt,lin3yb7_w_xy2_kind.rowRest. tauto. Qed.
Section Lean.
Variables (n m i:nat) (d:ldat) (W:Z) (xs:nat->Z) (pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (lU (level n) m i).
Local Notation D := (lM (level n) m i).
Local Notation h := (thirdLength (lU (level n) m i)).
Local Notation q := (sl (lU (level n) m i)).
Hypothesis K : 9<=ka<=ka.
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
 pose proof (lin3yb7_w_xy2_lean.lean_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KL.
 pose proof (lin3yb7_w_xy2_lean.strip_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KS.
 pose proof (lin3yb7_w_xy2_lean.train_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KT.
 rewrite Eu' in KL,KS,KT. specialize (KL Upm' Pm Ab' Tp'). specialize (KS Upm' Pm Ab' Tp' Fh Fc). specialize (KT Upm' Pm Ab' Tp' Fh Fc).
 assert (Dc:(u mod 2=0 /\ (100*lP ka i u<867*4^Z.of_nat (lSz ka i))%Z) \/ (u mod 2=0 -> (867*4^Z.of_nat (dP d)<=100*rowPrice d r u)%Z)).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|E];[|right;intro;contradiction]. rewrite Pr,Sz. destruct (Z_lt_ge_dec (100*lP ka i u) (867*4^Z.of_nat (lSz ka i))) as [L|L];[left;exact (conj E L)|right;intros _;lia]. }
 destruct Dc as [(Ev & Lo)|Hi].
 - assert (NS:~rest_strip ka m i). { intro G. apply NR. split;[exact (conj Lt (conj Ab Bt))|right;split;[exact Ev|split;[exact Lo|exact G]]]. }
   unfold rest_strip in NS. cbv zeta in NS.
   assert (Sl:(8*4^Z.of_nat (dP d)+11*Z.of_nat (dP d)+95<=rowPrice d r u)%Z).
   { rewrite Pr,Sz. destruct (Z_lt_ge_dec (lP ka i u) (8*4^Z.of_nat (lSz ka i)+11*Z.of_nat (lSz ka i)+95)) as [L|L];[exfalso;apply NS;left;exact L|lia]. }
   assert (Dl:lin3xw4_row.underLimit (dP d) (rowPrice d r u) \/ lin3yb7_w_xy2_lean.trainAt (dP d) (rowPrice d r u)).
   { rewrite Pr,Sz. assert (Dl:{lin3xw4_row.underLimit (lSz ka i) (lP ka i u)}+{~lin3xw4_row.underLimit (lSz ka i) (lP ka i u)}) by apply Z_le_dec.
     destruct Dl as [L|L];[left;exact L|right]. destruct (Z_le_gt_dec (15*chargeAt (lSz ka i) (lP ka i u)) (512*4^Z.of_nat (lSz ka i))) as [A|A];[exfalso;apply NS;right;left;exact (conj L A)|].
     assert (Dd:lin3xv9_deep.deepFall (lSz ka i) (lP ka i u) \/ ~lin3xv9_deep.deepFall (lSz ka i) (lP ka i u)).
     { unfold lin3xv9_deep.deepFall. destruct (lin3xu2_core.cascadeH (lSz ka i) (lSz ka i/2-1) (lP ka i u)) as [ws [[[q0 e] T] v0]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q0)+6+lin3e774_residue.scale (lSz ka i/2)) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dd as [Y|Y];[split;[change (lin3e774_residue.scale (lSz ka i)) with (4^Z.of_nat (lSz ka i))%Z;lia|exact (conj Lo Y)]|exfalso;apply NS;do 2 right;split;[lia|exact Y]]. }
   assert (Two:exists o fo,lin3yb7_w_xy2_lean.leanGives d xs h q D pm o fo (valueAt d r D 0<=AP (dP d))%Z).
   { destruct Dl as [L|L].
     - destruct (KS Ev Sl L) as (e & G). do 2 eexists. unfold lin3yb7_w_xy2_lean.leanGives in *. rewrite Eu' in G |- *. exact G.
     - pose proof (KT Ev L) as G. do 2 eexists. unfold lin3yb7_w_xy2_lean.leanGives in *. rewrite Eu' in G |- *. exact G. }
   destruct Two as (o & fo & G). exists o,fo. intro v. unfold lin3yb7_w_xy2_lean.leanGives in G. rewrite Eu' in G. destruct (G v) as (A & B & C & E).
   split;[exact A|]. split;[exact B|]. split;[exact C|]. intros _ Cp. apply E. rewrite val by lia. rewrite Sz. exact (Cp Ev Lo).
 - specialize (KL Hi). do 2 eexists. intro v. unfold lin3yb7_w_xy2_lean.leanGives in KL. rewrite Eu' in KL. destruct (KL v) as (A & B & C & E). split;[exact A|]. split;[exact B|]. split;[exact C|]. intros Sv _. exact (E Sv).
Qed.
End Lean.
(* THE LAW OF A ROW TWO DATES BEFORE ITS DEADLINE, EVERY PRICE: paid (word cutFields), missed (rear Some), slot 3 (carries), slot 1 above and below 352/15 X, slots 0 and 2 *)
Theorem two_law n m b i : 1<=i -> lM (level n) m i=lU (level n) m i+2 -> ~restAt (level n) m i -> ~carry_top (level n) m i -> (b=true -> ~goneAt (level n) m i) -> rowLaw n m b (carryL (level n) m i) i.
Proof.
 intros I1 Ed NR NC Gn d W xs pm F. set (ka:=level n) in *. unfold rowFacts in F. cbv zeta in F. fold ka in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Ze & (Up & Pm) & _ & Rd & (Fh & Fc) & Pd). specialize (Pd I1).
 set (u:=lU ka m i) in *. set (D:=lM ka m i) in *. assert (Lt:u<D) by lia. assert (Up2:S u<pm) by lia. assert (Eg:u+2<=D) by lia.
 assert (Tb:tieN ka m i=false) by (unfold lin3yb7_w_yb1_ckind.tieN;apply Nat.eqb_neq;fold u D;lia). unfold rowGives.
 destruct (missN ka m i) eqn:Ms.
 - assert (Cs:carryL ka m i=false) by (unfold lin3yb7_w_xy2_kind.carryL;rewrite Ms;apply andb_false_r). rewrite Cs.
   destruct (lean_any2 n m i d W xs pm K I El Ek Ep R Ra Li Co Dh Mny Bw Ma U9 Big Ze Up2 Pm Fh Fc Ms NR) as (o & fo & Any).
   destruct (Any (wordN ka m i d (xs 0))) as (A & B & C & E). exists u,(wordN ka m i d (xs 0)),(Some o),(fun _:front=>fo).
   split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[|split;[lia|discriminate]].
   intros Eb Mk _. apply (E Mk). intros Ev Lo. destruct (Z_lt_ge_dec (AP (lSz ka i)) (lX ka i (lM ka m i) 0)) as [H|H];[exfalso|exact (Z.ge_le _ _ H)].
   exact (Gn Eb (conj (miss_true _ _ _ Ms) (conj Ev (conj Lo H)))).
 - assert (Cq:carryL ka m i=carryN ka m i) by (unfold lin3yb7_w_xy2_kind.carryL;rewrite Ms;apply andb_true_r). rewrite Cq. unfold lin3yb7_w_yb1_ckind.carryN. rewrite Tb. cbn [negb andb]. fold u.
   destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (thirdLength u)+sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
   assert (Mp0:(0<W)%Z) by (pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia));lia).
   assert (Pr:rowPrice d (xs 0) u=lP ka i u).
   { change (valueAt d (xs 0) u (u/2)=lX ka i u (u/2)). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
   assert (Sz:dP d=lSz ka i) by exact Ep.
   assert (V8:(4^Z.of_nat (dP d)<=8*rowPrice d (xs O) u)%Z).
   { rewrite Pr,Sz. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m i))) as [E|E];[fold u D in E;lia|]. exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil ka i) _ (lin3w11_rows.size_ge ka i ltac:(clear - K;lia)) eq_refl E). }
   assert (Wd:lin3xu2_seed.windowed (dP d) (dh d) (rowPrice d (xs 0) u)).
   { pose proof (lin3yb7_w_xy2_lean.wind n i d W xs (thirdLength u) (sl u) K I El Ep R Co Dh BigT Fh Fc) as G. rewrite Eu' in G. exact G. }
   destruct (paidN ka m i) eqn:Pb;cbn [negb andb].
   + unfold lin3yb7_w_yb1_ckind.paidN in Pb. apply Z.leb_le in Pb. fold u in Pb.
     pose proof (lin3yb7_w_yb1_spare.paid_kind6 n i d W xs (thirdLength u) (sl u) D pm K ltac:(lia) El Ek Ep R Ra Li Co Dh Q BigT Ze ltac:(rewrite Eu';exact Up) Pm) as G. rewrite Eu' in G.
     destruct (G ltac:(rewrite Pr,Sz;exact Pb)) as (A & B & C & E).
     exists u,(cutFields d (xs 0) (thirdLength u) (sl u)),(@None (list run->list run)),(fun _:front=>lin3x12_guard.cutFront (sl u)).
     split;[exact (end_plain _ _ _ _ _ _ A)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|discriminate].
   + unfold lin3yb7_w_yb1_ckind.paidN in Pb. apply Z.leb_gt in Pb. fold u in Pb.
     assert (Cap:(lP ka i u<=AP (lSz ka i))%Z).
     { destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i u)) as [A|A];[exfalso;apply (lin3yb7_w_xy2_kind.miss_false _ _ _ Ms);split;[exact Lt|fold u;lia]|lia]. }
     assert (Mg:lin3e774_residue.middle (dP d) (rowPrice d (xs 0) u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d (xs 0) u))) by exact (lin3yb7_w_xz0_mid.middle_good _ _ _ Wd).
     destruct (Nat.eqb_spec (sl u) 3) as [Q3|Q3].
     * (* slot 3 *)
       assert (Rc:row_carry ka m i) by exact (conj Lt (conj Cap Q3)).
       assert (C11:(2*lP ka i u<=11*4^Z.of_nat (lSz ka i))%Z).
       { destruct (Z_le_dec (2*lP ka i u) (11*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso;apply NC;split;[exact Rc|left;exact (proj1 (Z.nle_gt _ _) H)]]. }
       pose proof (lin3yb7_w_xy9_two.carry_kind2 n i d W xs (thirdLength u) (sl u) D pm K ltac:(lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Q BigT Ze) as G. rewrite Eu' in G.
       destruct (G Up2 Pm V8 Eg ltac:(rewrite Pr,Sz;exact Pb) Q3 ltac:(rewrite Pr,Sz;exact Cap) ltac:(rewrite Pr,Sz;exact C11) Mg) as (A & B & C & E).
       { destruct (le_lt_dec i 1) as [L|L];[right;intros b0 c0;exact (Rd L (thirdLength u) b0 c0 _)|left].
         rewrite Pr,Sz. destruct (Z_lt_ge_dec (lP ka i u) (5*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso]. apply NC. split;[exact Rc|right;split;[lia|fold u;lia]]. }
       exists (S u),(bareOf d (xs 0) u (thirdLength u)),(@None (list run->list run)),(fun _:front=>FE).
       split;[exact (conj A eq_refl)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|]. intros _ fr. discriminate.
     * destruct (Z_lt_ge_dec (352*4^Z.of_nat (lSz ka i)) (15*chargeAt (lSz ka i) (lP ka i u))) as [Hi|Lo].
       -- destruct (Nat.eq_dec (sl u) 1) as [Q1|Q1].
          ++ (* slot 1, high: the leaning row of lin3yb7_w_xz0_high *)
             assert (M4:u mod 4=2). { rewrite Eu,Q1. unfold lin3e565_seed.thirdDate. replace (9+4*thirdLength u+1) with (2+(2+thirdLength u)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
             pose proof (lin3yb7_w_xz0_high.high_kind n i d W xs (thirdLength u) (sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Ze) as G. rewrite Eu' in G.
             specialize (G Up2 Pm Fh Fc M4 ltac:(rewrite Pr,Sz;exact Cap) ltac:(rewrite Pr,Sz;exact Hi)).
             destruct (G (lin3e729_caller.returnFields d (xs 0) u)) as (A & B & C & E). rewrite Eu' in A,B,C,E.
             exists u. do 3 eexists. split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|discriminate].
          ++ (* slots 0 and 2 *) assert (Du:lin3xt3_lrows.dueKind 0 d (xs 0) u (sl u)).
             { unfold lin3xt3_lrows.dueKind. rewrite Pr. change (PL ka (S (S i))) with (lSz ka i) in *. rewrite Sz. destruct (Nat.eq_dec (sl u) 1) as [X1|X1];[left;split;[exact X1|split;[lia|split;[exact Cap|split;[exact Pb|left;lia]]]]|right;split;[lia|exact Cap]]. }
             pose proof (lin3yb7_w_xy9_two.due_kind2 n i d W xs (thirdLength u) (sl u) D pm K ltac:(lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 BigT Ze) as G. rewrite Eu' in G.
             destruct (G Up2 Pm V8 Eg 0 Du (fun _=>Mg)) as (A & B & C & E).
             exists (S u),(dueOf d (xs 0) u),(@None (list run->list run)),(fun _:front=>lin3xt3_lcut.dueFront (sl u)).
             split;[exact (end_plain _ _ _ _ _ _ A)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|discriminate].
       -- (* slots 0, 1, 2 *) assert (Du:lin3xt3_lrows.dueKind 0 d (xs 0) u (sl u)).
          { unfold lin3xt3_lrows.dueKind. rewrite Pr. change (PL ka (S (S i))) with (lSz ka i) in *. rewrite Sz. destruct (Nat.eq_dec (sl u) 1) as [X1|X1];[left;split;[exact X1|split;[lia|split;[exact Cap|split;[exact Pb|left;lia]]]]|right;split;[lia|exact Cap]]. }
          pose proof (lin3yb7_w_xy9_two.due_kind2 n i d W xs (thirdLength u) (sl u) D pm K ltac:(lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 BigT Ze) as G. rewrite Eu' in G.
          destruct (G Up2 Pm V8 Eg 0 Du (fun _=>Mg)) as (A & B & C & E).
          exists (S u),(dueOf d (xs 0) u),(@None (list run->list run)),(fun _:front=>lin3xt3_lcut.dueFront (sl u)).
          split;[exact (end_plain _ _ _ _ _ _ A)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|discriminate].
Qed.
Theorem edge_law n m b i : 1<=i -> lin3yb1_kind.row_edge (level n) m i -> S (lU (level n) m i)<>lM (level n) m i -> ~carry_top (level n) m i -> rowLaw n m b (carryL (level n) m i) i.
Proof.
 intros I1 (Lt & Cap & Ed) Nn NC. apply two_law;[exact I1|lia| |exact NC|].
 - intros ((_ & A & _) & _). lia.
 - intros _ ((_ & A & _) & _). lia.
Qed.
