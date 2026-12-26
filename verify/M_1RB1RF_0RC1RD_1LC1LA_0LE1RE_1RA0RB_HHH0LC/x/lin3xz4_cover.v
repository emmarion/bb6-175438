(* lin3xz4_cover (stage lin3xz4): THE ROWS COVER OF PINCH / FOLD WITHOUT THE CLAUSE "PRICE OVER 10.66 X".
     row_miss6 = lin3xx7_cover.row_miss4 minus that clause;  ROWGAPH k = GAP_miss6 k \/ GAP_edge4 k, inside lin3xz2_cover.ROWGAPZ (gapH_in);
     row_stateH : a row's state or its gap;  rows_coverH, rows_coverH_again : arrival and rows for every root, or ROWGAPH.  All else is imported from lin3xz2_cover / lin3xy4_cover.  Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz4_law lin3xz2_cover lin3xz2_num lin3xz2_row lin3xz2_tie lin3xz2_pass lin3xy4_cut lin3xy4_pass lin3xy4_raise lin3xy4_state lin3xy4_rows lin3xy4_gate lin3xy4_grow lin3xy4_cell lin3h78_wide lin3w11_rows lin3xx7_cover lin3xi2_spent lin3xi2_seed lin3xi2_visit lin3e786_test lin3i49_final lin3f34_rows lin3xy1_near lin3xx7_law lin3xx7_pass lin3xy4_grow lin3xw3_cover lin3xw9_cover lin3xw9_top lin3xw4_row lin3xw4b_row lin3xu2_core lin3e772_index lin3ya8_z_xv4_entry lin3xw4b_cover lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_cover lin3xy4_state lin3xy4_cover lin3xz2_cover.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation RowsL := lin3ya8_z_xv4_prod.RowsL.
Local Notation again := lin3ya6_three.again.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Opaque lin3e227_upper.tollL AP valueAt wideMarker lin3e570_row.rowPrice rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation rowsX := lin3xy4_grow.rowsX.
Local Notation rowDate := lin3xw4_row.rowDate.
Local Notation Untied k j := (rU k j<rM k j).
(* lin3xx7_cover.row_miss4 without its clause "price over 1066/100 tops" *)
Definition row_miss6 k j : Prop := row_missL k j /\ ((1<=j /\ S (rU k j)=rM k j) \/ (rU k j mod 2=0 /\ (price k j<8*top k j+11*Z.of_nat (dP (rD k j))+95)%Z) \/
 (rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z /\ (lin3xw4b_row.thinBelow k j \/ lin3xw4b_row.thinAbove k j))).
Definition GAP_miss6 k : Prop := exists j,j+5<=k /\ row_miss6 k j.
Definition ROWGAPH (k:nat) : Prop := GAP_miss6 k \/ GAP_edge4 k.
Theorem miss6_in k : GAP_miss6 k -> GAP_miss4 k.
Proof. intros (j & J & A & B). exists j. split;[exact J|]. split;[exact A|]. destruct B as [B|B];[left;exact B|do 2 right;exact B]. Qed.
Theorem gapH_in k : ROWGAPH k -> ROWGAPZ k. Proof. intros [G|G];[left;exact (miss6_in k G)|right;exact G]. Qed.
Theorem row_stateH n0 j : let k:=level (S n0) in 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodY k j st) \/ row_miss6 k j \/ (1<=j /\ row_edge k j).
Proof.
 intros k K8 J Cb H. destruct (row_stateY n0 j K8 J Cb H) as [G|[(A & B)|G]];[left;exact G| |do 2 right;exact G]. fold k in A,B.
 assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (missL_form k j A) as ((B1 & B2) & _). pose proof A as ((Lt & _) & _).
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[right;left;exact (conj A (or_introl (conj (near_row k j K8 Ed) Ed)))|].
 destruct B as [B|[B|B]];[right;left;exact (conj A (or_introl B))| |right;left;exact (conj A (or_intror B))].
 left. pose proof (zero_low k j K J4 Cb H) as Z0. pose proof (lin3xy4_law.floor_of k j K J) as F49. assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity. rewrite Tp in B.
 assert (X0:(0<4^Z.of_nat (dP (rD k j)))%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (Rd:lin3xy4_law.rowDate k j (rM k j)) by (split;[lia|split;[apply le_n|exact (saved_pos k j (rM k j-1) K J4 ltac:(lia) Z0)]]).
 assert (Fm:rU k j mod 4=3 -> lin3xv4_link.leanFront (rU k j)=F1) by (intro M3;unfold lin3xv4_link.leanFront;rewrite M3;reflexivity).
 pose proof (lin3xz4_law.law_high k j K J Rd ltac:(lia) B2) as L. eexists (Any false (fun b T=>lawRow k j (lin3xu0_state.lim k j b) _ T) (fun _=>_)).
 split;[lia|]. split;[exact (lin3xy4_rows.any_law n0 j _ _ K J4 L Fm)|]. split;[exact B2|discriminate].
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Theorem all_statesH len : len+4<=k -> (exists sts,forall i,i<len -> GoodY k i (sts i)) \/ ROWGAPH k.
Proof.
 assert (K8:8<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia).
 pose proof (m7 n0 z Kz) as K. pose proof (c24 n0 z Kz) as C2. induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (row_stateH n0 len K8 J C2 H) as [(st & F)|[A|A]];
  [|right;left;exists len;exact (conj J A)|do 2 right;exists len;exact (conj (proj1 A) (conj J (proj2 A)))].
 left. exists (fun i=>if i=?len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
Theorem clean_orH : (exists sts,CleanZ n0 z sts) \/ ROWGAPH k.
Proof.
 pose proof (m7 n0 z Kz) as K. assert (K9:9<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia). pose proof (lin3xw9_top.top_dates k K9) as D.
 destruct (all_statesH (3+z) ltac:(lia)) as [(sts & G0)|G];[|right;exact G].
 assert (T:rU k 0<>rM k 0) by (pose proof (lin3xy1_near.two_far k ltac:(lia));lia).
 assert (G:forall i,i<3+z -> GoodY k i (plainC n0 sts i)) by (intros i I;exact (plainC_good n0 z Kz Z1 Rg sts i ltac:(lia) (G0 i I))).
 assert (N:forall i,xCarry (plainC n0 sts i)=true -> i<3+z -> S i<=z) by (intros i E I;exact (low_carry n0 z Kz Z1 Rg i D (carryY n0 _ i (G i I) E) I)).
 left. exists (plainC n0 sts). split;[exact G|]. split;[exact N|]. split;[|exact (conj T D)].
 intros j J E. pose proof (N j E J) as Lo. split;[exact (wide_up n0 j _ K9 ltac:(lia) (carryY n0 _ j (G j J) E) (G (S j) ltac:(lia)))|].
 intros f U. rewrite (plainC_carry n0) in E. unfold plainC. rewrite E. reflexivity.
Qed.
Theorem rows_coverH : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ ROWGAPH k.
Proof.
 destruct clean_orH as [(sts & Cl)|G];[left|right;exact G]. exists (xrowsB k 0 false (rowsX k sts 0 (3+z))). split;[exact (clean_entryX n0 z Kz Z1 Rg sts Cl)|]. intro f. apply (clean_rowsX n0 z Kz Z1 Rg sts Cl false f).
 apply rx_plain;[exact (m7 n0 z Kz)|pose proof (m7 n0 z Kz);lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: row two's deadline raised by one *)
Theorem rows_coverH_again : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ ROWGAPH k.
Proof.
 intros M X. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_orH as [(sts & Cl)|G];[left|right;exact G].
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs.
 exists (xrowsB k 0 false (rowsX k sts 0 (3+z))),(xrowsB k 0 true (rowsX k sts 0 (3+z))).
 split;[exact (with_again n0 z _ _ (clean_entryX n0 z Kz Z1 Rg sts Cl) (againX n0 z Kz Z1 Rg sts Cl M))|exact (clean_rowsX n0 z Kz Z1 Rg sts Cl true FE (raiseX n0 z Kz Z1 Rg sts Cl Rs))].
Qed.
End Cover.
