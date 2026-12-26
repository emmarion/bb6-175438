(* lin3ya4_high3, by hand (stage lin3ya4): NO ROW AT A DATE 0 mod 4 OVER 352/15 TOPS IS WITHOUT A LAW, any row, both registers.
   high_room  : over 472/15 tops lin3xx7_law.lowRoom holds (lin3xv7_three.rung_low, rung 1);
   cell_none  : the rest of the fee in the collision cell is never thin: lin3xy4_cell.rest_thin (stage lin3xy4: 2-adic value of the row's prices), for lin3ya4_high2.rowRest;
   high_state : so the row is lin3xy6_rows.GoodK with a law.   No level cap, no width, no test. *)

From L3 Require lin3ya4_high1 lin3xy6_law lin3xy6_rows lin3xw8b_num lin3xx7_state lin3xx7_law lin3xs6_z_f27_link.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xw4_link lin3e725_tag lin3e716_iter lin3e766_roll lin3xs6_z_f10_guard lin3xs6_z_i42_link lin3i03_meter lin3ya8_z_xu3_core lin3ya8_z_xv4_link lin3e729_caller lin3w11_rows lin3h78_wide lin3e714_train lin3xu2_core lin3xu2_seed lin3e772_index lin3e774_residue lin3f27_link.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Notation slot0 := lin3xy6_law.slot0.
Local Notation price_at k j u := (rowPrice (rD k j) (rR k j) u).
From L3 Require lin3ya4_high2 lin3xy4_cell lin3xv7_three lin3xy6_rows lin3xx7_state lin3xv6_kind.
Section Row.
Variables k j : nat.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Hypothesis Cb : 24<=lin3e671_law.rootDate k.
Hypothesis Up : forall i,j=S i -> 13<=lin3xu0_row.rU k i.
Hypothesis U13 : 13<=u.
Hypothesis Hg : lin3xv6_kind.row_high0 k j.
Hypothesis Lo : (352*X<15*chargeAt P y)%Z.
Lemma mod3 : (y mod 4=3)%Z.
Proof. exact (lin3e725_tag.plain_digit d r u (u/2) (lin3xu0_row.row_plain k j K J) ltac:(pose proof (Nat.div_lt u 2 ltac:(lia) ltac:(lia));lia)). Qed.
Lemma high_room : (472*X<15*chargeAt P y)%Z -> lin3xx7_law.lowRoom k j.
Proof.
 intro Hi. destruct Hg as (_ & M4 & Cap & _). right. rewrite (proj2 (Z.leb_gt _ _) Hi).
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 refine (lin3xv7_three.rung_low P 1 y Rs0 ltac:(lia) mod3 Cap _ (le_n _)).
 assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (scale P) in *. lia.
Qed.
Lemma cell_none : (3999*X<150*chargeAt P y)%Z -> (15*chargeAt P y<=472*X)%Z -> ~lin3xw8b_num.thin7 P (lin3ya4_high2.rowRest k j).
Proof.
 intros Lw Hi T. destruct Hg as (_ & M4 & _). assert (Y0:(0<=y)%Z) by (pose proof (lin3xu0_row.row_reg k j K J) as RA;pose proof (lin3w11_rows.size_pow _ (proj1 (proj1 RA)));unfold chargeAt in Lw;lia).
 pose proof (lin3xi2_spent.date40 u M4 ltac:(lia)) as Ph.
 pose proof (lin3xy4_cell.rest_at k j K J5 Ph Y0 Lw Hi) as ((v & Ec) & Eg & _). apply (lin3xy4_cell.rest_thin k j K J5 Ph Y0 Lw Hi).
 rewrite Eg. unfold lin3ya4_high2.rowRest,lin3ya4_high1.restRow in T. cbv zeta in T. unfold lin3xv6_kind.price in T. rewrite Ec in T.
 replace (u-2) with (S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u))) in T by lia. replace (u-1) with (S (S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)))) in T by lia. exact T.
Qed.
Theorem high_state : exists Sl f,lin3xy6_rows.GoodK k j (lin3xx7_state.Law Sl f).
Proof.
 pose proof Hg as (Jm & M4 & Cap & _). assert (Ev:u mod 2=0) by (pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
 pose proof (lin3xv6_kind.zero_low k j K J Cb Up) as Z0. pose proof (lin3xu0_state.saved_pos k j (m-1) K J ltac:(lia) Z0) as Last.
 assert (Go:lin3xx7_law.lowRoom k j -> exists Sl f,lin3xy6_rows.GoodK k j (lin3xx7_state.Law Sl f)).
 { intro Rm. destruct (lin3xy6_law.low_law k j K J U13 Jm Last Ev Cap Lo Rm) as (Sl & Lf & Rd). exists Sl,(lin3xw4_link.deepFront u).
   split;[|exact (conj (lin3xy6_rows.even_row k j K J U13 Jm Last Ev Cap) Rd)]. split;[exact U13|]. split;[exact Lf|]. intro E3. exfalso. rewrite M4 in E3. discriminate E3. }
 destruct (Z_lt_le_dec (472*X) (15*chargeAt P y)) as [H|H];[exact (Go (high_room H))|].
 destruct (Z_lt_le_dec (3999*X) (150*chargeAt P y)) as [L|L].
 - destruct (lin3ya4_high2.cell_law k j K J U13 Jm Last M4 Cap Lo H) as [T|(Sl & Lf & Rd)];[destruct (cell_none L H T)|]. exists Sl,FV.
   split;[|exact (conj (lin3xy6_rows.even_row k j K J U13 Jm Last Ev Cap) Rd)]. split;[exact U13|]. split;[exact Lf|]. intro E3. exfalso. rewrite M4 in E3. discriminate E3.
 - apply Go. right. rewrite (proj2 (Z.leb_le _ _) H). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. exact L.
Qed.
End Row.
