(* lin3xy4_cut (stage lin3xy4; from lin3xx7_cover by work/lin3xy4/gen2.py, cut to the two theorems used): A ROW'S STATE WITHOUT THE BOUND 2 (16 k + 80) <= date.
     row_stateC : lin3xx7_cover.row_state with the laws of lin3xy4_law, no low cut;  all_statesC : the same for a list of rows. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy4_law lin3xx7_cover lin3xy1_near lin3xx7_law lin3xx7_pass lin3xx7_grow lin3xw3_cover lin3xw9_cover lin3xw9_top lin3xw4_row lin3xw4b_row lin3xu2_core lin3e772_index lin3ya8_z_xv4_entry lin3xw4b_cover lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_state lin3xx7_cover.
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
Local Notation rowsX := lin3xx7_grow.rowsX.
Local Notation rowDate := lin3xy4_law.rowDate.
Theorem row_stateC k j : 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodX k j st) \/ row_miss4 k j \/ (1<=j /\ row_edge k j) \/ row_high4 k j.
Proof.
 intros K8 J Cb H. assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (zero_low k j K J4 Cb H) as Z0.
 pose proof (lin3xy4_law.floor_of k j K J) as F49. assert (U13:13<=rU k j) by lia.
 assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity.
 assert (Rd:S (rU k j)<rM k j -> rowDate k j (rM k j)).
 { intros Jm. split;[exact Jm|]. split;[apply le_n|]. exact (saved_pos k j (rM k j-1) K J4 ltac:(lia) Z0). }
 assert (Mk:forall Sl f,LawF k j Sl f -> rU k j mod 2=0 -> exists st,GoodX k j st) by (intros Sl f L E;exists (Law Sl f);refine (conj U13 (conj L _));intro E3;exfalso;pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);lia).
 destruct (fact_ofE k j K J4 Cb H) as [A|[A|[A|[A|[A|F]]]]].
 - exfalso. unfold row_low in A. lia.
 - pose proof A as ((Lt & B1 & B2) & Nl). destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[right;left;exact (conj A (or_introl (conj (near_row k j K8 Ed) Ed)))|]. assert (Jm:S (rU k j)<rM k j) by lia.
   specialize (Rd Jm).
   destruct (Z_lt_ge_dec (1066*top k j) (100*price k j)) as [T1|T1];[right;left;exact (conj A (or_intror (or_introl T1)))|].
   destruct (Nat.eq_dec (rU k j mod 2) 1) as [Od|Od].
   { left. destruct (lin3xy4_law.law_lean k j K J Rd Od B1 ltac:(rewrite <-Tp;lia)) as (Sl & f & L & Ef). exists (Law Sl f). refine (conj U13 (conj L _)). intro E3. rewrite Ef. unfold lin3xv4_link.leanFront. rewrite E3. reflexivity. }
   assert (Ev0:rU k j mod 2=0) by (pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   destruct (Z_lt_ge_dec (price k j) (8*top k j+11*Z.of_nat (dP (rD k j))+95)) as [T2|T2];[right;left;exact (conj A (or_intror (or_intror (or_introl (conj Ev0 T2)))))|].
   assert (Ev:rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z).
   { destruct (missL_form k j A) as (_ & [G|[G|[G|G]]]);[exfalso;lia|exfalso;lia|exact G|exfalso;lia]. }
   destruct Ev as (Ev & T3). rewrite Tp in T2.
   assert (Dc:lin3xw4_row.underLimit (dP (rD k j)) (price k j) \/ ~lin3xw4_row.underLimit (dP (rD k j)) (price k j)) by (unfold lin3xw4_row.underLimit;lia).
   destruct Dc as [U|U].
   + left. destruct (lin3xy4_law.law_deep k j K J Rd Ev ltac:(lia) U) as (Sl & f & L). exact (Mk Sl f L Ev).
   + destruct (lin3xw4b_row.rest_split k j K J4 U T3) as [T|T].
     * left. destruct (lin3xy4_law.law_train k j K J Rd Ev T) as (Sl & f & L). exact (Mk Sl f L Ev).
     * right. left. split;[exact A|]. do 3 right. exact (conj Ev (conj T3 T)).
 - do 2 right. left. split;[|exact A]. destruct A as (Ed & _). exact (near_row k j K8 Ed).
 - pose proof A as (Jm & M2 & Cap & Hi).
   assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   left. destruct (lin3xy4_law.law_low k j K J (Rd Jm) Ev Cap Hi (or_introl M2)) as (Sl & f & L). exact (Mk Sl f L Ev).
 - pose proof A as (Jm & M0 & Cap & Hi).
   assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   destruct (Z_le_gt_dec (15*chargeAt (dP (rD k j)) (price k j)) (352*top k j)) as [B|B];[do 3 right;exact (conj A (or_introl B))|].
   match goal with |- ?G => destruct (Z_lt_ge_dec (3999*top k j) (150*chargeAt (dP (rD k j)) (lin3xu2_core.lowered (dP (rD k j)) (if Z.leb (15*chargeAt (dP (rD k j)) (price k j)) (472*top k j) then 0 else 1) (price k j)))) as [T|T] end;[do 3 right;exact (conj A (or_intror T))|].
   left. destruct (lin3xy4_law.law_low k j K J (Rd Jm) Ev Cap ltac:(rewrite Tp in B;lia) (or_intror (Z.ge_le _ _ T))) as (Sl & f & L). exact (Mk Sl f L Ev).
 - left. exists (Old (kindE k j)). exact (conj U13 (conj eq_refl F)).
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Theorem all_statesC len : len+4<=k -> (exists sts,forall i,i<len -> GoodX k i (sts i)) \/ GAP_miss4 k \/ GAP_edge4 k \/ GAP_high4 k.
Proof.
 assert (K8:8<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia).
 pose proof (m7 n0 z Kz) as K. pose proof (c24 n0 z Kz) as C2. induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (row_stateC k len K8 J C2 H) as [(st & F)|[A|[A|A]]];
  [|right;left;exists len;exact (conj J A)|do 2 right;left;exists len;exact (conj (proj1 A) (conj J (proj2 A)))|do 3 right;exists len;exact (conj J A)].
 left. exists (fun i=>if i=?len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
End Cover.
