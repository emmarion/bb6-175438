(* lin3yb7_w_xy2_kind (stage lin3xy2), written by work/lin3xy2/gen_kind.py from lin3yb7_w_xy1_ckind (Section Kind): THE KINDS OF THE LINE'S ROWS WHEN ANY ROW MAY LEAN.
   rowGapL k m i = lin3xy1's row gap with the missed row (AP < price < toll) cut down to rowRest: S (S u) >= deadline, 100 y > 1066 X, or an even date below 8.67 X that is the sliver, one of the two thin price windows, or
   whose marker 0 is spent at the deadline while the row below carries.
   rows_offM, bumped_offM -> lin3xy2_step.rowsGivenM.  No level by itself, no step bound. *)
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
(* A MISSED ROW THAT NO LAW COVERS *)
Definition rest_strip (k m i:nat) : Prop := let P:=lSz k i in let y:=lP k i (lU k m i) in
 (y<8*4^Z.of_nat P+11*Z.of_nat P+95)%Z \/
 (~lin3xw4_row.underLimit P y /\ (15*chargeAt P y<=512*4^Z.of_nat P)%Z) \/
 ((512*4^Z.of_nat P<15*chargeAt P y)%Z /\ ~lin3xv9_deep.deepFall P y).
Definition rowRest (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i /\ (lM k m i<=lU k m i+2 \/ (1066*4^Z.of_nat (lSz k i)<100*lP k i (lU k m i))%Z \/
 lU k m i mod 2=0 /\ (100*lP k i (lU k m i)<867*4^Z.of_nat (lSz k i))%Z /\
  (rest_strip k m i \/ (exists j,i=S j /\ carryN k m j=true) /\ (AP (lSz k i)<lX k i (lM k m i) 0)%Z)).
Definition rowGapL (k m i:nat) : Prop := rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_kind.row_high2 k m i \/ lin3yb1_kind.row_mid2 k m i \/ carryGap k m i.
Theorem gapL_in k m i : rowGapL k m i -> rowGapC k m i.
Proof. unfold rowGapL,rowGapC,rowRest. tauto. Qed.
(* row two at the low root, visited once more *)
Definition twoGone (k m:nat) : Prop := lin3yb1_kind.row_miss k m 0 /\ lU k m 0 mod 2=0 /\ (100*lP k 0 (lU k m 0)<867*4^Z.of_nat (lSz k 0))%Z /\ (AP (lSz k 0)<lX k 0 (lM k m 0) 0)%Z.
Definition missN (k m i:nat) : bool := negb (tieN k m i) && negb (paidN k m i) && Z.ltb (AP (lSz k i)) (lP k i (lU k m i)).
Lemma miss_true k m i : missN k m i=true -> lin3yb1_kind.row_miss k m i.
Proof.
 unfold missN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN. intro H. apply andb_prop in H as [H A]. apply andb_prop in H as [T B]. apply negb_true_iff in T,B. apply Nat.eqb_neq in T. apply Z.leb_gt in B. apply Z.ltb_lt in A.
 split;[pose proof (lin3yb1_date.date_dead k m i);lia|lia].
Qed.
Lemma miss_false k m i : missN k m i=false -> ~lin3yb1_kind.row_miss k m i.
Proof.
 intros H (L & A & B). unfold missN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN in H. assert (Ne:lU k m i<>lM k m i) by (clear - L;lia). rewrite (proj2 (Nat.eqb_neq _ _) Ne),(proj2 (Z.leb_gt _ _) B),(proj2 (Z.ltb_lt _ _) A) in H. discriminate.
Qed.
Lemma miss_plain k m i : missN k m i=false -> ~rowGapL k m i -> ~rowGapC k m i.
Proof. intros H N G. pose proof (miss_false k m i H). apply N. unfold rowGapL. unfold rowGapC in G. tauto. Qed.
(* the line's decks have the width and residue of the pinch decks *)
Lemma deck_two k a b c : dh (lin3e41_fin.d3K k a b c)=dh (lin3xu0_row.rD k 0) /\ dc (lin3e41_fin.d3K k a b c)=dc (lin3xu0_row.rD k 0).
Proof. split;cbv [lin3xu0_row.rD lin3e437_six.secondD lin3e41_fin.d3K dh dc];reflexivity. Qed.
Lemma deck_row k j : dh (dscG k j)=dh (lin3xu0_row.rD k (S j)) /\ dc (dscG k j)=dc (lin3xu0_row.rD k (S j)).
Proof.
 destruct j as [|z];[split;cbv [lin3xu0_row.rD lin3i31_tower.dscG lin3h36_four.e4 lin3e41_fin.d4K dh dc];reflexivity|].
 rewrite (lin3xg2_orbit.row_profile k z). split;reflexivity.
Qed.
Definition carryL (k m i:nat) : bool := carryN k m i && negb (missN k m i).
Definition dateL (k m i:nat) : nat := if missN k m i then lU k m i else dateN k m i.
Lemma keep_plain d r u m : lin3yb1_again.keepRow d r u m -> keepM d r u m None.
Proof. exact (fun H=>H). Qed.
Lemma choose {A:Type} (a0:A) (Pr:nat->A->Prop) N : (forall j,j<=N -> exists a,Pr j a) -> exists f,forall j,j<=N -> Pr j (f j).
Proof.
 induction N as [|N IH];intro H.
 - destruct (H 0 (le_n _)) as (a & Ha). exists (fun _:nat=>a). intros j J. replace j with 0 by lia. exact Ha.
 - destruct IH as (f & Hf0). { intros j J. exact (H j ltac:(lia)). } destruct (H (S N) (le_n _)) as (a & Ha). exists (fun j:nat=>if Nat.eqb j (S N) then a else f j). intros j J.
   destruct (Nat.eqb_spec j (S N)) as [->|Ne];[exact Ha|exact (Hf0 j ltac:(lia))].
Qed.
(* ONE LEANING ROW OF THE LINE, from its rectangle: some rear, some front *)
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
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D<=S pm.
Hypothesis Fh : dh d=dh (lin3xu0_row.rD ka i).
Hypothesis Fc : dc d=dc (lin3xu0_row.rD ka i).
Hypothesis Ms : missN ka m i=true.
Hypothesis NG : ~rowGapL ka m i.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma val w a : a<=w -> valueAt d r w a=lX ka i w a. Proof. exact (lin3yb1_rect.value_is ka i d r w a W (proj1 R) El Ek Bw Ma). Qed.
Theorem lean_any : exists o fo,forall v,endM d r h u pm v (Some o) /\ keepM d r u pm (Some o) /\ linkM false d r u D D v (Some o) (fun _=>fo) /\
 (((valueAt d r D 0<=AP (dP d))%Z \/ spentMark d r D) -> (u mod 2=0 -> (100*lP ka i u<867*4^Z.of_nat (lSz ka i))%Z -> (lX ka i D 0<=AP (lSz ka i))%Z) -> linkM true d r u D (S D) v (Some o) (fun _=>fo)).
Proof.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). destruct (miss_true _ _ _ Ms) as (Lt & Ab & Bt).
 assert (Pr:rowPrice d r u=lP ka i u) by (change (valueAt d r u (u/2)=lP ka i u);apply val;apply Nat.Div0.div_le_upper_bound;lia).
 assert (Sz:dP d=lSz ka i) by exact Ep.
 assert (NR:~rowRest ka m i) by (intro G;apply NG;left;exact G).
 assert (Eg:u+2<D). { destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply NR;exact (conj (conj Lt (conj Ab Bt)) (or_introl E))|exact E]. }
 assert (Tp:(100*lP ka i u<=1066*4^Z.of_nat (lSz ka i))%Z).
 { destruct (Z_le_gt_dec (100*lP ka i u) (1066*4^Z.of_nat (lSz ka i))) as [E|E];[exact E|exfalso;apply NR]. split;[exact (conj Lt (conj Ab Bt))|right;left;lia]. }
 assert (Eu':thirdDate h+q=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK ka (S i) v) Big Eu') as BigT.
 assert (Upm':S u<pm) by lia. assert (Ab':(AP (dP d)<rowPrice d r u)%Z) by (rewrite Pr,Sz;exact Ab). assert (Tp':(100*rowPrice d r u<=1066*4^Z.of_nat (dP d))%Z) by (rewrite Pr,Sz;exact Tp).
 pose proof (lin3yb7_w_xy2_lean.lean_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KL.
 pose proof (lin3yb7_w_xy2_lean.strip_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KS.
 pose proof (lin3yb7_w_xy2_lean.train_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as KT.
 rewrite Eu' in KL,KS,KT. specialize (KL Upm' Pm Ab' Tp'). specialize (KS Upm' Pm Ab' Tp' Fh Fc). specialize (KT Upm' Pm Ab' Tp' Fh Fc).
 assert (Dc:(u mod 2=0 /\ (100*lP ka i u<867*4^Z.of_nat (lSz ka i))%Z) \/ (u mod 2=0 -> (867*4^Z.of_nat (dP d)<=100*rowPrice d r u)%Z)).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|E];[|right;intro;contradiction]. rewrite Pr,Sz. destruct (Z_lt_ge_dec (100*lP ka i u) (867*4^Z.of_nat (lSz ka i))) as [L|L];[left;exact (conj E L)|right;intros _;lia]. }
 destruct Dc as [(Ev & Lo)|Hi].
 - assert (NS:~rest_strip ka m i). { intro G. apply NR. split;[exact (conj Lt (conj Ab Bt))|do 2 right;split;[exact Ev|split;[exact Lo|left;exact G]]]. }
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
Section Kind.
Variables (n m c:nat).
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
Hypothesis K : 9<=ka<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Hypothesis NG : forall i,i+5<=ka -> ~rowGapL ka m i.
Let Two := lin3yb7_w_xy1_kind.Two n m c K Lim Tp NT CM.
Let Rect := lin3yb7_w_xy1_kind.Rect n m c K Lf Lim Tp NT CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let row_dt := lin3yb1_kind.row_dt n m K Tp.
Let row_mj := lin3yb1_kind.row_mj n m.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Definition ccL (j:nat) : bool := Nat.ltb j M && carryL ka m (S j).
Local Notation CT := (carryL ka m 0).
Lemma carry_facts i : carryL ka m i=true -> i+5<=ka -> row_carry ka m i.
Proof.
 intros C I. unfold carryL in C. apply andb_prop in C as [C Nm]. apply negb_true_iff in Nm. unfold lin3yb7_w_yb1_ckind.carryN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN in C. apply andb_prop in C as [C Q3]. apply andb_prop in C as [T Pb]. apply Nat.eqb_eq in Q3. apply negb_true_iff in T,Pb. apply Nat.eqb_neq in T. apply Z.leb_gt in Pb.
 assert (Ltd:U i<D i) by (pose proof (lin3yb1_date.date_dead ka m i);lia). split;[exact Ltd|]. split;[|exact Q3].
 destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i (U i))) as [A|A];[exfalso;apply (miss_false _ _ _ Nm);split;[exact Ltd|lia]|lia].
Qed.
Lemma carry_low i : carryL ka m i=true -> i+5<=ka -> S i+5<=ka /\ U (S i)<D (S i) /\ ~tallAt ka m (S i) /\ (2*lP ka i (U i)<=11*4^Z.of_nat (lSz ka i))%Z.
Proof.
 intros C I. pose proof (carry_facts i C I) as Rc. assert (Nc:~carryGap ka m i) by (intro G;apply (NG i I);do 4 right;exact G).
 assert (H6:S i+5<=ka).
 { destruct (Nat.eq_dec i (ka-5)) as [E|N];[exfalso|lia]. pose proof Tp as Tp1. destruct Tp1 as (_ & _ & _ & _ & E5 & M5). destruct Rc as (L & _). rewrite E in L. lia. }
 split;[exact H6|]. split.
 - destruct (Nat.eq_dec (U (S i)) (D (S i))) as [E|E];[exfalso;apply Nc;do 2 right;left;exact (conj Rc E)|]. pose proof (lin3yb1_date.date_dead ka m (S i)). lia.
 - split;[intro G;apply Nc;do 3 right;exact (conj Rc G)|]. destruct (Z_le_dec (2*lP ka i (U i)) (11*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso;apply Nc;left;split;[exact Rc|left;exact (proj1 (Z.nle_gt _ _) H)]].
Qed.
Lemma cc_is j : j<=M -> ccL j=carryL ka m (S j).
Proof.
 intro J. unfold ccL. destruct (Nat.ltb_spec j M) as [L|L];[reflexivity|]. cbn [andb]. destruct (carryL ka m (S j)) eqn:C;[exfalso|reflexivity].
 destruct (carry_low (S j) C ltac:(lia)) as (H & _). lia.
Qed.
Lemma under_is j : j<=M -> under CT ccL j=carryL ka m j. Proof. intro J. destruct j as [|j];[reflexivity|]. exact (cc_is j ltac:(lia)). Qed.
Lemma carry_over j : c<=j -> ccL j=false.
Proof.
 intro J. unfold ccL. destruct (Nat.ltb_spec j M) as [L|L];[|reflexivity]. cbn [andb]. destruct (carryL ka m (S j)) eqn:C;[exfalso|reflexivity].
 destruct (carry_low (S j) C ltac:(lia)) as (I6 & Lt & _). pose proof (proj1 Ti j ltac:(lia)) as T1. pose proof (row_dt (S j) ltac:(lia)) as Edt. pose proof (row_mj (S j)) as Emj. cbn [lin3ex6u_y01h_rows.Mf] in Emj. lia.
Qed.
Lemma mark_gen j d r W : j<=M -> carryL ka m j=true -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT ka (S j) -> dP d=PL ka (S (S j)) -> lin3e27_geo.vL (lamT (S j)) (kapT ka (S j)) r=W -> (16336*W=lin3w11_mass.massR ka j)%Z ->
 (valueAt (ds j) (bT j) (Mj j) 0<=AP (dP (ds j)))%Z \/ spentMark (ds j) (bT j) (Mj j).
Proof.
 intros J C Dv El Ek Ep B Ma. pose proof (carry_facts j C ltac:(lia)) as (_ & _ & Q3). destruct (carry_low j C ltac:(lia)) as (_ & _ & _ & C11). pose proof (low j ltac:(lia)) as L49.
 destruct (lin3yb1_date.split_date (U j) ltac:(lia)) as (Eu & _). rewrite Q3 in Eu.
 destruct (lin3xg2_rows.coords n j) as (El' & Ek' & Ep'). rewrite row_mj. change (D (S j)) with (thirdLength (U j)). rewrite (lin3i27_grow.baseT_low n d2 ds j).
 assert (E4:U j=4*(thirdLength (U j)+3)) by (unfold thirdDate in Eu;lia). set (t:=thirdLength (U j)+3) in *. replace (thirdLength (U j)) with (t-3) by (unfold t;lia).
 refine (next_mark ka j d r W (ds j) (xs j 0) _ t K7 Dv El Ek Ep B Ma (proj1 (Rect j J)) El' Ek' Ep' (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) _).
 rewrite (lin3yb1_rect.value_is ka j d r (4*t) (2*t) W Dv El Ek B Ma ltac:(lia)),Ep. unfold lin3yb1_date.lP in C11. rewrite E4 in C11. replace (4*t/2) with (2*t) in C11 by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
 change (PL ka (S (S j))) with (lSz ka j). pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz ka j)) ltac:(lia)). lia.
Qed.
Lemma mark_row j : j<=M -> carryL ka m j=true -> (valueAt (ds j) (bT j) (Mj j) 0<=AP (dP (ds j)))%Z \/ spentMark (ds j) (bT j) (Mj j).
Proof.
 intros J C. destruct j as [|i].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). exact (mark_gen 0 d2 amK _ J C (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7)).
 - destruct (lin3xg2_rows.coords n i) as (El & Ek & Ep).
   exact (mark_gen (S i) (ds i) (xs i 0) _ J C (proj1 (Rect i ltac:(lia))) El Ek Ep (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM i ltac:(lia)) (lin3xg2_rows.row_mass n K i)).
Qed.
Local Notation uu := (fun j=>dateL ka m (S j)).
Local Notation vv := (fun j=>wordN ka m (S j) (ds j) (bT j)).
Local Notation u2 := (dateL ka m 0).
Local Notation v2 := (wordN ka m 0 d2 amK).
Lemma date_in i : i+5<=ka -> U i<D i -> U i<=dateL ka m i<=D i /\ (dateL ka m i=U i \/ U i+2<D i /\ dateL ka m i=S (U i)).
Proof.
 intros I L. unfold dateL. destruct (missN ka m i) eqn:Ms;[lia|]. unfold lin3yb7_w_yb1_ckind.dateN. destruct (tieN ka m i || paidN ka m i) eqn:Tp0;[lia|]. apply orb_false_elim in Tp0 as [Tb Pb]. unfold lin3yb7_w_yb1_ckind.paidN in Pb. apply Z.leb_gt in Pb.
 assert (Cap:(lP ka i (U i)<=AP (lSz ka i))%Z).
 { destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i (U i))) as [A|A];[exfalso;apply (miss_false _ _ _ Ms);split;[exact L|lia]|lia]. }
 destruct (le_lt_dec (D i) (U i+2)) as [E|E];[exfalso;apply (NG i I);right;left;split;[exact L|split;[exact Cap|exact E]]|lia].
Qed.
Lemma dates_row j : j<=M -> dt Hf qf j<=uu j<=Mj j.
Proof.
 intro J. pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. rewrite Edt,Emj. cbv beta. pose proof (lin3yb1_date.date_dead ka m (S j)) as Dd.
 destruct (Nat.eq_dec (U (S j)) (D (S j))) as [E|E];[|exact (proj1 (date_in (S j) ltac:(lia) ltac:(lia)))].
 unfold dateL,missN,lin3yb7_w_yb1_ckind.dateN,lin3yb7_w_yb1_ckind.tieN. rewrite (proj2 (Nat.eqb_eq _ _) E). cbn [negb andb orb]. lia.
Qed.
Lemma dates_two : dt2 h2x q2<=u2<m.
Proof.
 pose proof two_dt as Edt. assert (Ed:D 0=S m) by reflexivity. destruct (date_in 0 ltac:(lia) ltac:(lia)) as (A & [B|(B & C)]);rewrite Edt;lia.
Qed.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>(Z.of_nat (Mj j)+1)%Z).
Let EMk := lin3yb1_kind.EM n K.
Lemma win1 j mm : j<=M -> uu j<=mm<=S (Mj j) -> Pnx (dP (ds j))+39+rowGrow (ds j) (bT j) (uu j) mm+4<=lin3e714_train.limit (dP (ds j)).
Proof. exact (lin3yb7_w_xy2_win.win_row n M m h2x q2 Hf qf u2 uu K EMk dates_two dates_row CR QE Late Gz j mm). Qed.
Lemma win2 mm : u2<=mm<=S (S m) -> Pnx (dP d2)+39+rowGrow d2 amK u2 mm+4<=lin3e714_train.limit (dP d2).
Proof. exact (lin3yb7_w_xy2_win.win_two n M m h2x q2 Hf qf u2 uu K EMk dates_two dates_row CR QE Late Gz mm). Qed.
Definition goodRow (j:nat) (o:option (list run->list run)) (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 (j<=c -> if ccL j then carryEnd (ds j) (bT j) (Hf j) (uu j) (Mj j) (vv j) /\ o=None else passM (ds j) (bT j) (Hf j) (uu j) (Mj j) (vv j) o) /\
 linkM (under CT ccL j) (ds j) (bT j) (uu j) (Mj j) (lin3yb7_w_xy2_rows.DD h2x Hf CT ccL j) (vv j) o f /\ dt Hf qf j<=uu j<=Mj j /\
 (c<j -> (uu j=dt Hf qf j /\ vv j=cutFields (ds j) (bT j) (Hf j) (qf j)) /\ o=None) /\
 (under CT ccL j=true -> keepM (ds j) (bT j) (uu j) (Mj j) o) /\ (ccL j=true -> forall fr,f fr<>lin3f27_link.FV).
Theorem kind_rowM j : j<=M -> exists a:option (list run->list run)*(lin3f27_link.front->lin3f27_link.front),goodRow j (fst a) (snd a) /\ (tieN ka m (S j)=true -> snd a=frontN ka m (S j)).
Proof.
 intro J. pose proof (dates_row j J) as Dr. pose proof (win1 j) as Wn. pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. pose proof (low (S j) ltac:(lia)) as L49. pose proof EMk as EM.
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (lin3xg2_orbit.facts_row n M K EM j J) as (_ & Ra & Li & Co & Dh).
 pose proof (Rect j J) as R. pose proof (lin3i27_grow.baseT_low n d2 ds j) as E0.
 unfold goodRow,lin3yb7_w_xy2_rows.DD. rewrite (under_is j J),(cc_is j J). destruct (tieN ka m (S j)) eqn:Tb.
 - assert (Ms:missN ka m (S j)=false) by (unfold missN;rewrite Tb;reflexivity). exists (@None (list run->list run),frontN ka m (S j)). cbn [fst snd]. split;[|reflexivity].
   pose proof Tb as Tb'. unfold lin3yb7_w_yb1_ckind.tieN in Tb'. apply Nat.eqb_eq in Tb'. assert (Eq:dt Hf qf j=Mj j) by (rewrite Edt,Emj;exact Tb').
   assert (Cj:carryL ka m j=false) by (destruct (carryL ka m j) eqn:C;[exfalso;destruct (carry_low j C ltac:(lia)) as (_ & L & _);lia|reflexivity]). rewrite Cj.
   assert (Cs:carryL ka m (S j)=false) by (unfold carryL,lin3yb7_w_yb1_ckind.carryN;rewrite Tb;reflexivity). rewrite Cs. specialize (Wn (Mj j) J ltac:(lia)). revert Dr Wn. unfold dateL. rewrite Ms. unfold lin3yb7_w_yb1_ckind.dateN,lin3yb7_w_yb1_ckind.wordN,lin3yb7_w_yb1_ckind.frontN. cbv zeta. rewrite Tb. cbn [orb]. change (thirdLength (U (S j))) with (Hf j). change (sl (U (S j))) with (qf j). rewrite <-Edt. intros Dr Wn.
   pose proof (lin3yb7_w_xy1_orbit.kind_tie n M h2x q2 c Hf qf K (lin3yb7_ready.slots_of _ _ _ _ _ _ Sz) Rect j J Eq) as (A & B).
   split;[intro Jc;exact (pass_plain _ _ _ _ _ _ (A Jc))|]. split;[|split;[lia|split;[intros _;split;[split;reflexivity|reflexivity]|split;discriminate]]].
   apply link_plain;[|exact Wn]. intros mg fr Mg _ _. destruct (B mg fr (conj Mg (Z.le_refl _))) as [G|G];[left|right;left];exact G.
 - assert (Lt:U (S j)<D (S j)) by (unfold lin3yb7_w_yb1_ckind.tieN in Tb;apply Nat.eqb_neq in Tb;pose proof (lin3yb1_date.date_dead ka m (S j));lia).
   assert (Jc:j<=c).
   { destruct (le_lt_dec j c) as [H|H];[exact H|exfalso]. destruct j as [|j'];[lia|]. pose proof (proj1 Ti j' ltac:(lia)) as T1. cbn [lin3ex6u_y01h_rows.Mf] in Emj. lia. }
   assert (Big:8*ka+400<=Hf j) by exact (proj2 (proj2 (proj2 Sz)) j Jc).
   assert (Gd:S j<=1 -> lin3e774_residue.middle (dP (ds j)) (rowPrice (ds j) (xs j 0) (U (S j))) -> lin3e774_land.good (dP (ds j)) (dh (ds j)) (lin3e774_residue.startT (dP (ds j)) (rowPrice (ds j) (xs j 0) (U (S j))))).
   { intros J0 Mi. assert (j=0) by lia. subst j. rewrite <-Edt in Mi|-*. set (x:=dt Hf qf 0) in *. revert Mi.
     apply (lin3e774_third.third_good ka (rowPrice (ds 0) (xs 0 0) x) ltac:(clear - K;lia)).
     pose proof (lin3i37_row.marked_age (ds 0) (xs 0 0) x 2 (proj1 R) Co El (age_all ka _ 2 _ _ Dh Big)) as Mk.
     specialize (Mk x (x/2) (le_n _) (le_n _)). assert (E1:dh (ds 0)=ka+9) by reflexivity. rewrite E1 in Mk. assert (E2:forall a:Z,a=dc (ds 0) -> a=dc (lin3h36_four.e4 ka 0)) by (intros a Ha;exact Ha). apply E2 in Mk. clear - Mk.
     assert (E3:forall d r v,rowPrice d r v=valueAt d r v (v/2)) by reflexivity. rewrite E3. revert Mk. generalize (valueAt (ds 0) (xs 0 0) x (x/2)). intros y Mk. rewrite Mk. unfold lin3h36_four.e4,lin3e41_fin.d4K,lin3e41_tow.dc. reflexivity. }
   assert (Rd:S j<=1 -> forall h b c0 x,lin3h32_line.massG (ds j) (lin3ex6u_y01h_rows.rowW ka j) (lin3h32_line.cfL (dlam (ds j)) (10+4*h) (5+2*h)) b -> lin3h32_line.massG (ds j) (lin3ex6u_y01h_rows.rowW ka j) (lin3h32_line.cfL (dlam (ds j)) (S (10+4*h)) (5+2*h)) c0 ->
     (0<=lin3e229_hit.hitY (dP (ds j)) b c0 x)%Z -> (8*lin3e229_hit.hitY (dP (ds j)) b c0 x+8<=23*4^Z.of_nat (2*S (dP (ds j))+2))%Z -> lin3e582_route.childReady (2*S (dP (ds j))+2) (lin3e229_hit.hitY (dP (ds j)) b c0 x)).
   { intros J0 h b c0 x. assert (j=0) by lia. subst j. unfold lin3ex6u_y01h_rows.rowW. rewrite <-lin3i40_rows.unit_three. exact (lin3yb7_w_yb1_one.ready_three ka h (ds 0) b c0 x K7 El Ek Ep). }
   pose proof (lin3yb7_w_xy1_kind.zero_row n m c K Lf Lim Tp NT CM j J) as Ze.
   pose proof (mark_row j J) as Mk. rewrite Emj in *.
   destruct (missN ka m (S j)) eqn:Ms.
   + (* the row leans *)
     assert (Cs:carryL ka m (S j)=false) by (unfold carryL;rewrite Ms;apply andb_false_r). rewrite Cs.
     destruct (lean_any n m (S j) (ds j) _ (xs j) (D (S j)) K ltac:(lia) El Ek Ep R Ra Li Co Dh (lin3xt3_lorbit.row_money n j) (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) (lin3yb7_ready.date_len ka (S (S j)) (U (S j)) ltac:(lia) ltac:(lia) Big) Ze Lt ltac:(lia) (proj1 (deck_row ka j)) (proj2 (deck_row ka j)) Ms (NG (S j) ltac:(lia))) as (o & fo & Any).
     specialize (Any (wordN ka m (S j) (ds j) (bT j))). rewrite <-E0 in Any. destruct Any as (A & B & C & E).
     exists (Some o,fun _:lin3f27_link.front=>fo). cbn [fst snd]. split;[|discriminate]. revert Dr. unfold dateL. rewrite Ms. intro Dr.
     split;[intros _;exact (end_passM _ _ _ _ _ _ _ A)|]. split.
     { destruct (carryL ka m j) eqn:Cj;[|exact C]. apply (E (Mk eq_refl)). intros Ev Lo. destruct (Z_lt_ge_dec (AP (lSz ka (S j))) (lX ka (S j) (D (S j)) 0)) as [H|H];[exfalso|lia].
       apply (NG (S j) ltac:(lia)). left. split;[exact (miss_true _ _ _ Ms)|]. do 2 right. split;[exact Ev|]. split;[exact Lo|right]. split;[|exact H]. exists j. split;[reflexivity|]. unfold carryL in Cj. apply andb_prop in Cj as [Cj _]. exact Cj. }
     split;[rewrite Edt;lia|]. split;[intro;lia|]. split;[intros _;exact B|discriminate].
   + (* a ledger row of lin3xy1 *)
     assert (Cq:carryL ka m (S j)=carryN ka m (S j)) by (unfold carryL;rewrite Ms;apply andb_true_r). rewrite Cq.
   destruct (lin3yb7_w_xy1_ckind.any_kind n m (S j) (ds j) _ (xs j) (D (S j)) K ltac:(lia) El Ek Ep R Ra Li Co Dh (lin3xt3_lorbit.row_money n j) (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) (lin3yb7_ready.date_len ka (S (S j)) (U (S j)) ltac:(lia) ltac:(lia) Big) Ze Lt ltac:(lia) (miss_plain _ _ _ Ms (NG (S j) ltac:(lia))) Gd Rd Tb)
    as (A & B & C & E & F & G).
     rewrite <-E0 in A,B,C,E. exists (@None (list run->list run),frontN ka m (S j)). cbn [fst snd]. split;[|discriminate]. revert Dr Wn. unfold dateL. rewrite Ms. intros Dr Wn.
     split;[intros _;destruct (carryN ka m (S j)) eqn:Cs;[exact (conj A eq_refl)|exact (end_passM _ _ _ _ _ _ _ (end_plain _ _ _ _ _ _ A))]|].
     split.
     { destruct (carryL ka m j) eqn:Cj.
       - apply link_plain;[exact (E (Mk eq_refl) (proj1 (proj2 (proj2 (carry_low j Cj ltac:(lia))))))|]. rewrite <-Emj. exact (Wn (S (Mj j)) J ltac:(lia)).
       - apply link_plain;[exact C|]. rewrite <-Emj. exact (Wn (Mj j) J ltac:(lia)). }
     split;[rewrite Edt;lia|]. split;[intro;lia|]. split;[intros _;exact (keep_plain _ _ _ _ B)|exact G].
Qed.
(* ROW TWO *)
Definition goodTwo (o:option (list run->list run)) (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 lin3yb7_w_xy2_rows.twoKind n m h2x q2 u2 v2 CT o f /\ linkM false d2 amK u2 (S m) (S m) v2 o f /\ keepM d2 amK u2 m o /\
 (((valueAt d2 amK (S m) 0<=AP (dP d2))%Z \/ spentMark d2 amK (S m)) -> ~tallAt ka m 0 -> ~twoGone ka m -> linkM true d2 amK u2 (S m) (S (S m)) v2 o f).
Theorem kind_twoM : exists a:option (list run->list run)*(lin3f27_link.front->lin3f27_link.front),goodTwo (fst a) (snd a).
Proof.
 pose proof dates_two as Dt. pose proof win2 as Wn.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof two_dt as Edt. pose proof (low 0 ltac:(lia)) as L49.
 assert (Ed:D 0=S m) by reflexivity.
 assert (Tb:tieN ka m 0=false) by (unfold lin3yb7_w_yb1_ckind.tieN;apply Nat.eqb_neq;lia).
 assert (Big:8*ka+400<=h2x) by exact (proj1 (proj2 (proj2 Sz))).
 assert (Ze:(valueAt d2 amK (D 0-1) 0<=AP (dP d2))%Z) by (rewrite Ed;replace (S m-1) with m by lia;exact (lin3yb7_w_xy1_kind.zero_two n m c K Lim Tp NT CM)).
 assert (Bw:lin3e27_geo.vL (lamT 1) (kapT ka 1) amK=lin3h32_rows.W2 ka).
 { pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Two))))) 0 ltac:(lia)) as M0. unfold lin3h32_line.massG in M0. rewrite El,Ek in M0. rewrite Z.pow_0_r in M0. rewrite Z.mul_1_l in M0. exact M0. }
 assert (Ma:(16336*lin3h32_rows.W2 ka=lin3w11_mass.massR ka 0)%Z) by (rewrite <-Bw,base2;exact (lin3x12_line.line_two ka K7)).
 unfold goodTwo,lin3yb7_w_xy2_rows.twoKind. rewrite <-Edt in *|-. destruct (missN ka m 0) eqn:Ms.
 - assert (Cs:CT=false) by (unfold carryL;rewrite Ms;apply andb_false_r). rewrite Cs.
   destruct (lean_any n m 0 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) m K ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xg2_orbit.two_size n K) (lin3xt3_lorbit.two_money n) Bw Ma ltac:(lia) (lin3yb7_ready.date_len ka 1 (U 0) ltac:(lia) ltac:(lia) Big) Ze NT ltac:(lia) (proj1 (deck_two ka 80 80 0)) (proj2 (deck_two ka 80 80 0)) Ms (NG 0 ltac:(lia))) as (o & fo & Any).
   specialize (Any (wordN ka m 0 d2 amK)). destruct Any as (A & B & C & E). exists (Some o,fun _:lin3f27_link.front=>fo). cbn [fst snd]. revert Dt. unfold dateL. rewrite Ms. intro Dt.
   split;[split;[exact A|split;[exact Dt|discriminate]]|]. split;[exact C|]. split;[exact B|]. intros Sv _ Ng. apply (E Sv). intros Ev Lo.
   destruct (Z_lt_ge_dec (AP (lSz ka 0)) (lX ka 0 (D 0) 0)) as [H|H];[exfalso|lia]. apply Ng. exact (conj (miss_true _ _ _ Ms) (conj Ev (conj Lo H))).
 - assert (Cq:CT=carryN ka m 0) by (unfold carryL;rewrite Ms;apply andb_true_r). rewrite Cq.
 destruct (lin3yb7_w_xy1_ckind.any_kind n m 0 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) m K ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xg2_orbit.two_size n K) (lin3xt3_lorbit.two_money n) Bw Ma ltac:(lia) (lin3yb7_ready.date_len ka 1 (U 0) ltac:(lia) ltac:(lia) Big) Ze NT ltac:(lia) (miss_plain _ _ _ Ms (NG 0 ltac:(lia)))) as (A & B & C & E & F & G).
 + intros _. apply (lin3e786_good.second_good ka (rowPrice d2 amK (U 0)) ltac:(clear - K;lia)). rewrite <-Edt.
   exact (lin3i37_row.marked_age d2 amK (dt2 h2x q2) 1 (proj1 Two) (lin3xg2_orbit.compatible_two n K) eq_refl (age_all ka d2 1 h2x q2 (lin3xg2_orbit.two_size n K) Big) _ _ (le_n _) (le_n _)).
 + intros _ h b c0 x.
   destruct (two_names ka) as (Pa & Pb & Pc).
   pose proof (lin3yb7_w_yb1_one.ready_two ka h d2 b c0 x K7 Pa Pb Pc) as Rt. cbv zeta in Rt.
   exact Rt.
 + exact Tb.
 + exists (@None (list run->list run),frontN ka m 0). cbn [fst snd]. revert Dt Wn. unfold dateL. rewrite Ms. intros Dt Wn. rewrite Ed in C,E.
   split;[split;[unfold endBM;destruct (carryN ka m 0);[exact (conj A eq_refl)|exact (end_plain _ _ _ _ _ _ A)]|split;[exact Dt|exact G]]|].
   split;[apply link_plain;[exact C|exact (Wn (S m) ltac:(lia))]|]. split;[exact (keep_plain _ _ _ _ B)|].
   intros Sv Nt _. apply link_plain;[exact (E Sv Nt)|exact (Wn (S (S m)) ltac:(lia))].
Qed.
Lemma front_topM ff f2 : (forall j,j<=M -> tieN ka m (S j)=true -> ff j=frontN ka m (S j)) -> forall f0:lin3f27_link.front,lin3xg2_free.lastG ff 0 (S M) (f2 f0:lin3f27_link.front)=lin3f27_link.F1.
Proof.
 intros Top f0. pose proof Tp as Tp1. destruct Tp1 as (E7 & M7 & E6 & M6 & E5 & M5).
 assert (A:forall j,S j=ka-7 \/ S j=ka-6 \/ S j=ka-5 -> ff j=lin3x20_guard.tieFront3 (qf j)).
 { intros j H. assert (T:tieN ka m (S j)=true) by (unfold lin3yb7_w_yb1_ckind.tieN;apply Nat.eqb_eq;destruct H as [H|[H|H]];rewrite H;lia). rewrite (Top j ltac:(lia) T). unfold lin3yb7_w_yb1_ckind.frontN. rewrite T. reflexivity. }
 replace (S M) with ((M-2)+3) by lia. rewrite last_split. cbn [lin3xg2_free.lastG]. replace (0+(M-2)) with (M-2) by lia.
 rewrite (A (M-2) ltac:(lia)),(A (S (M-2)) ltac:(lia)),(A (S (S (M-2))) ltac:(lia)).
 assert (Q1:qf (M-2)=1) by (unfold lin3yb1_date.sf;replace (S (M-2)) with (ka-7) by lia;rewrite E7;reflexivity).
 assert (Q2:qf (S (M-2))=2) by (unfold lin3yb1_date.sf;replace (S (S (M-2))) with (ka-6) by lia;rewrite E6;reflexivity).
 assert (Q0:qf (S (S (M-2)))=0) by (unfold lin3yb1_date.sf;replace (S (S (S (M-2)))) with (ka-5) by lia;rewrite E5;reflexivity).
 rewrite Q1,Q2,Q0. generalize (lin3xg2_free.lastG ff 0 (M-2) (f2 f0)). intros [| |];reflexivity.
Qed.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Lemma all_kinds : exists o2 f2 oo ff,goodTwo o2 f2 /\ (forall j,j<=M -> goodRow j (oo j) (ff j)) /\ forall f0:lin3f27_link.front,lin3xg2_free.lastG ff 0 (S M) (f2 f0:lin3f27_link.front)=lin3f27_link.F1.
Proof.
 destruct kind_twoM as ((o2 & f2) & T2). destruct (choose (@None (list run->list run),fun f:lin3f27_link.front=>f) _ M kind_rowM) as (g & G).
 exists o2,f2,(fun j=>fst (g j)),(fun j=>snd (g j)). split;[exact T2|]. split;[intros j J;exact (proj1 (G j J))|]. apply front_topM. intros j J. exact (proj2 (G j J)).
Qed.
(* MAIN 1 *)
Theorem rows_offM : rowsGivenM n m CR QE (fun B B1=>B1=B) (fun _=>True).
Proof.
 destruct all_kinds as (o2 & f2 & oo & ff & (T2 & L2 & _) & Kd & Fr).
 exact (lin3yb7_w_xy2_rows.rows_givenM n M m h2x q2 c Hf qf u2 v2 uu vv CT ccL o2 oo K EMk Lf Lim Room Ch (lin3yb7_ready.slots_of _ _ _ _ _ _ Sz) ltac:(pose proof (proj1 (lin3yb1_date.hf_two ka m (proj1 K) Tp)) as A2;pose proof (proj1 Ch) as B2;unfold dt2,thirdDate in B2;clear - A2 B2;lia) Ti Rect Two f2 ff carry_over T2 Kd CR QE Late Gz Fr L2).
Qed.
(* MAIN 2: the low root of remainder 3 visits row two once more *)
Theorem bumped_offM : lin3yb1_own.rootC ka=4*m+15 -> (lin3yb1_root.rootX ka<=15*4^Z.of_nat (upperP ka))%Z -> ~tallAt ka m 0 -> ~twoGone ka m ->
 rowsGivenM n m CR QE (lin3xy2_low.visitedMap (Pnx (upperP ka)) (lin3e570_row.rowIn (lin3e41_fin.d3K ka 0 0 0) amK (S m))) (fun f=>f=FE).
Proof.
 intros EC X15 Nt Ng. destruct all_kinds as (o2 & f2 & oo & ff & (T2 & _ & Go & L2) & Kd & Fr).
 exact (lin3yb7_w_xy2_rows.rows_bumpedM n M m h2x q2 c Hf qf u2 v2 uu vv CT ccL o2 oo K EMk Lf Lim Room Ch (lin3yb7_ready.slots_of _ _ _ _ _ _ Sz) ltac:(pose proof (proj1 (lin3yb1_date.hf_two ka m (proj1 K) Tp)) as A2;pose proof (proj1 Ch) as B2;unfold dt2,thirdDate in B2;clear - A2 B2;lia) Ti Rect Two f2 ff carry_over T2 Kd CR QE Late Gz Fr Go
  (L2 (lin3yb7_w_xy1_kind2.four_two n m c K Lim Tp NT CM EC X15) Nt Ng)).
Qed.
End Kind.
