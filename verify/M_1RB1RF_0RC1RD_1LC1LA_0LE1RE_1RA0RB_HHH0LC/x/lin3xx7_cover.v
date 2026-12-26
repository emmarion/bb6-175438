(* lin3xx7_cover, by hand (stage lin3xx7; frame of lin3xy0_cover): THE ROWS COVER WITH A CARRY ROW AT ANY INDEX AND WITH ROW LAWS AS STATES (lin3xx7_state).
     Gone from lin3xy0_cover.ROWGAPT: GAP_spent_high (every even date 2 mod 4 with price at most AP has a law) and GAP_carry_up (a Carry row at any index, lin3xx7_pass) and GAP_two_tie (lin3xy1_near.two_far).
     ROWGAP4 k, what is left:
       GAP_miss4   a price between AP and the toll with no law: date + 1 = deadline (row three or higher); price over 1066/100 tops; or an EVEN date with the price within 11 P + 95 of 8 tops, or in one of the two thin sets at 128/15 tops (an odd date from AP on is a lean);
       GAP_edge4   date + 1 = deadline, price at most AP, row three or higher (lin3xy1_near.two_far: row two is five short);
       GAP_high4   date 0 mod 4, price over 11/2 tops: either 15 A <= 352 tops (the carry law's range ends at 11/2), or the older word does not fit behind the short one (lowered charge over 26.66 tops);
       GAP_next4 : the row above a Carry row is not paid (any index);   GAP_low_cut.
     gap4_in : ROWGAP4 is inside ROWGAPT, or GAP_low_cut (which ROWGAP_date does not contain any more).   rows_cover4, rows_cover_again4 : arrival and rows for every root, or ROWGAP4.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy1_near lin3xx7_law lin3xx7_pass lin3xx7_grow lin3xw3_cover lin3xw9_cover lin3xw9_top lin3xw4_row lin3xw4b_row lin3xu2_core lin3e772_index lin3ya8_z_xv4_entry lin3xw4b_cover lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_state.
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
Local Notation rowDate := lin3xw4_row.rowDate.
Definition row_miss4 k j : Prop := row_missL k j /\ ((1<=j /\ S (rU k j)=rM k j) \/ (1066*top k j<100*price k j)%Z \/ (rU k j mod 2=0 /\ (price k j<8*top k j+11*Z.of_nat (dP (rD k j))+95)%Z) \/
 (rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z /\ (lin3xw4b_row.thinBelow k j \/ lin3xw4b_row.thinAbove k j))).
Definition row_high4 k j : Prop := row_high0 k j /\ ((15*chargeAt (dP (rD k j)) (price k j)<=352*top k j)%Z \/
 (3999*top k j<150*chargeAt (dP (rD k j)) (lin3xu2_core.lowered (dP (rD k j)) (if Z.leb (15*chargeAt (dP (rD k j)) (price k j)) (472*top k j) then 0 else 1) (price k j)))%Z).
(* a date under 13, or an untied row under the bound 2(16k+80) that lin3xw4_row.rowDate asks: the second case is GAP_low_cut *)
Definition cut_low k j : Prop := row_low k j \/ (rU k j<rM k j /\ rU k j<2*(16*k+80)).
Definition GAP_miss4 k : Prop := exists j,j+5<=k /\ row_miss4 k j.
Definition GAP_edge4 k : Prop := exists j,1<=j /\ j+5<=k /\ row_edge k j.
Definition GAP_high4 k : Prop := exists j,j+5<=k /\ row_high4 k j.
Definition GAP_next4 k : Prop := exists j,j+5<=k /\ carriesL k j /\ (2*price k j<=11*top k j)%Z /\ ~paid k (S j).
Definition ROWGAP4 k : Prop := GAP_miss4 k \/ GAP_edge4 k \/ GAP_high4 k \/ GAP_next4 k \/ lin3xw3_cover.GAP_low_cut k.
Theorem gap4_in k : ROWGAP4 k -> ROWGAPT k \/ lin3xw3_cover.GAP_low_cut k.
Proof.
 intro G. unfold ROWGAP4 in G. unfold ROWGAPT. destruct G as [(j & J & G & _)|[(j & _ & J & G)|[(j & J & G & _)|[(j & J & Cj & _ & P)|G]]]];[left|left|left|left|right;exact G].
 - left. exists j. exact (conj J G).
 - right. left. exists j. exact (conj J G).
 - do 3 right. left. exists j. exact (conj J G).
 - destruct (Nat.le_gt_cases j 1) as [S1|S1];[do 6 right;left;exists j;exact (conj S1 (conj Cj P))|do 5 right;left;exists j;exact (conj S1 (conj J Cj))].
Qed.
(* ONE ROW AND ITS STATE *)
Definition GoodX k j (st:xstate) : Prop := 13<=rU k j /\ match st with Old s => s=kindE k j /\ GoodE k j | Law Sl f => LawF k j Sl f /\ (rU k j mod 4=3 -> f=F1) end.
Lemma near_row k j : 8<=k -> S (rU k j)=rM k j -> 1<=j.
Proof. intros K E. destruct j as [|j];[exfalso;pose proof (lin3xy1_near.two_far k K);lia|lia]. Qed.
Theorem row_state k j : 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodX k j st) \/ cut_low k j \/ row_miss4 k j \/ (1<=j /\ row_edge k j) \/ row_high4 k j.
Proof.
 intros K8 J Cb H. assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (zero_low k j K J4 Cb H) as Z0.
 destruct (Nat.lt_ge_cases (rU k j) 13) as [L13|U13];[right;left;left;exact L13|].
 assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity.
 assert (Rd:S (rU k j)<rM k j -> 2*(16*k+80)<=rU k j -> rowDate k j (rM k j)).
 { intros Jm Bg. split;[exact Jm|]. split;[exact Bg|]. split;[apply le_n|]. exact (saved_pos k j (rM k j-1) K J4 ltac:(lia) Z0). }
 assert (Lw:S (rU k j)<rM k j -> 2*(16*k+80)<=rU k j \/ cut_low k j).
 { intro Jm. destruct (Nat.lt_ge_cases (rU k j) (2*(16*k+80))) as [B|B];[right;right;split;[lia|exact B]|left;exact B]. }
 assert (Mk:forall Sl f,LawF k j Sl f -> rU k j mod 2=0 -> exists st,GoodX k j st) by (intros Sl f L E;exists (Law Sl f);refine (conj U13 (conj L _));intro E3;exfalso;pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);lia).
 destruct (fact_ofE k j K J4 Cb H) as [A|[A|[A|[A|[A|F]]]]].
 - right. left. left. exact A.
 - pose proof A as ((Lt & B1 & B2) & Nl). destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[do 2 right;left;exact (conj A (or_introl (conj (near_row k j K8 Ed) Ed)))|]. assert (Jm:S (rU k j)<rM k j) by lia.
   destruct (Lw Jm) as [Bg|L];[|right;left;exact L]. specialize (Rd Jm Bg).
   destruct (Z_lt_ge_dec (1066*top k j) (100*price k j)) as [T1|T1];[do 2 right;left;exact (conj A (or_intror (or_introl T1)))|].
   destruct (Nat.eq_dec (rU k j mod 2) 1) as [Od|Od].
   { left. destruct (lin3xx7_law.law_lean k j K J4 Rd Od B1 ltac:(rewrite <-Tp;lia)) as (Sl & f & L & Ef). exists (Law Sl f). refine (conj U13 (conj L _)). intro E3. rewrite Ef. unfold lin3xv4_link.leanFront. rewrite E3. reflexivity. }
   assert (Ev0:rU k j mod 2=0) by (pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   destruct (Z_lt_ge_dec (price k j) (8*top k j+11*Z.of_nat (dP (rD k j))+95)) as [T2|T2];[do 2 right;left;exact (conj A (or_intror (or_intror (or_introl (conj Ev0 T2)))))|].
   assert (Ev:rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z).
   { destruct (missL_form k j A) as (_ & [G|[G|[G|G]]]);[exfalso;lia|exfalso;lia|exact G|exfalso;lia]. }
   destruct Ev as (Ev & T3). rewrite Tp in T2.
   assert (Dc:lin3xw4_row.underLimit (dP (rD k j)) (price k j) \/ ~lin3xw4_row.underLimit (dP (rD k j)) (price k j)) by (unfold lin3xw4_row.underLimit;lia).
   destruct Dc as [U|U].
   + left. destruct (lin3xx7_law.law_deep k j K J4 Rd Ev ltac:(lia) U) as (Sl & f & L). exact (Mk Sl f L Ev).
   + destruct (lin3xw4b_row.rest_split k j K J4 U T3) as [T|T].
     * left. destruct (lin3xx7_law.law_train k j K J4 Rd Ev T) as (Sl & f & L). exact (Mk Sl f L Ev).
     * do 2 right. left. split;[exact A|]. do 3 right. exact (conj Ev (conj T3 T)).
 - do 3 right. left. split;[|exact A]. destruct A as (Ed & _). exact (near_row k j K8 Ed).
 - pose proof A as (Jm & M2 & Cap & Hi). destruct (Lw Jm) as [Bg|L];[|right;left;exact L].
   assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   left. destruct (lin3xx7_law.law_low k j K J4 (Rd Jm Bg) Ev Cap Hi (or_introl M2)) as (Sl & f & L). exact (Mk Sl f L Ev).
 - pose proof A as (Jm & M0 & Cap & Hi). destruct (Lw Jm) as [Bg|L];[|right;left;exact L].
   assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   destruct (Z_le_gt_dec (15*chargeAt (dP (rD k j)) (price k j)) (352*top k j)) as [B|B];[do 4 right;exact (conj A (or_introl B))|].
   match goal with |- ?G => destruct (Z_lt_ge_dec (3999*top k j) (150*chargeAt (dP (rD k j)) (lin3xu2_core.lowered (dP (rD k j)) (if Z.leb (15*chargeAt (dP (rD k j)) (price k j)) (472*top k j) then 0 else 1) (price k j)))) as [T|T] end;[do 4 right;exact (conj A (or_intror T))|].
   left. destruct (lin3xx7_law.law_low k j K J4 (Rd Jm Bg) Ev Cap ltac:(rewrite Tp in B;lia) (or_intror (Z.ge_le _ _ T))) as (Sl & f & L). exact (Mk Sl f L Ev).
 - left. exists (Old (kindE k j)). exact (conj U13 (conj eq_refl F)).
Qed.
Lemma factX k j st : GoodX k j st -> xFact k j st.
Proof. destruct st as [s|Sl f];intros (_ & A & B);[subst s;exact (proj1 (proj2 (proj2 B)))|exact A]. Qed.
Lemma paidX k j st : 7<=k -> j+4<=k -> GoodX k j st -> paid k j -> st=Old (Reg Paid).
Proof.
 intros K J G P. destruct st as [s|Sl f];destruct G as (_ & A & B).
 - rewrite A,(paid_reg k j K J P). reflexivity.
 - exfalso. destruct A as (_ & _ & T & _). destruct P as (_ & P). change (price k j<rowToll k j)%Z in T. lia.
Qed.
Definition RX (k j:nat) (b:bool) (st:xstate) (f:lin3f27_link.front) : Prop := forall lo hi,Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+xrowG k j b st+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (xnext f (Z.of_nat (rU k j)) st,3) lo hi (xrowG k j b st) 1 (xrowB k j b st).
Lemma rx_old k j b f : RW k j b f -> RX k j b (Old (kindE k j)) f. Proof. intro R. exact R. Qed.
Lemma rx_law k j b Sl f0 f : LawF k j Sl f0 -> (b=true -> raisedOK k j /\ f<>FV) -> RX k j b (Law Sl f0) f.
Proof. intros (_ & _ & _ & _ & W) Rs lo hi Lo Hi. exact (W b f lo hi Rs Lo Hi). Qed.
Lemma rx_plain k j st f : 7<=k -> j+4<=k -> GoodX k j st -> RX k j false st f.
Proof. intros K J G. destruct st as [s|Sl f0];destruct G as (_ & A & B);[subst s;exact (rx_old _ _ _ _ (rw_plain k j f K J B))|apply (rx_law k j false Sl f0 f A);discriminate]. Qed.
Theorem rowsX_walk k sts : 7<=k -> forall len j b f,j+len+3<=k -> (forall i,j<=i<j+len -> GoodX k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> sts (S i)=Old (Reg Paid)) -> (0<len -> RX k j b (sts j) f) ->
 forall lo hi,Z.to_nat (10+Z.of_nat (j+len)-536870912)+(liftP len (dP (rD k j))+39)<=lo -> hi+xrowsG k j b (rowsX k sts j len)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (xlast f (rowsX k sts j len),3) lo hi (xrowsG k j b (rowsX k sts j len)) len (xrowsB k j b (rowsX k sts j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f Ln G Ca Rw lo hi Lo Hi;[exact (lin3ya8_z_xv4_state.walk_none _ _ _ _ _)|].
 rewrite lin3xx7_grow.rowsX_S in Hi|-*. cbn [xrowsG xrowsB xlast] in Hi|-*. set (st:=sts j) in *. set (f1:=xnext f (Z.of_nat (rU k j)) st) in *.
 pose proof (Rw ltac:(lia)) as R0. unfold RX in R0. fold f1 in R0.
 destruct len as [|len].
 - unfold lin3xx7_grow.rowsX in *. cbn [List.seq List.map xrowsG xrowsB xlast lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. apply R0;[lia|exact Hi].
 - assert (R1:RX k (S j) (xCarry st) (sts (S j)) f1).
   { destruct (xCarry st) eqn:Ec;[|exact (rx_plain k (S j) _ f1 K ltac:(lia) (G (S j) ltac:(lia)))].
     pose proof (carry_is st Ec) as E. pose proof (Ca j (le_n _) ltac:(lia) Ec) as P1. pose proof (factX k j (sts j) (G j ltac:(lia))) as Fj. fold st in Fj. rewrite E in Fj. cbn [xFact eFact] in Fj.
     pose proof (G (S j) ltac:(lia)) as G1. rewrite P1 in G1|-*. destruct G1 as (_ & P2 & G1).
     assert (Q:RX k (S j) true (Old (kindE k (S j))) f1).
     { apply rx_old. apply (lin3xy0_row.rw_tall k (S j) K ltac:(lia) f1 G1 (eq_sym P2) (carry_raises k j K ltac:(lia) Fj)). unfold f1. rewrite E. discriminate. }
     rewrite <-P2 in Q. exact Q. }
   pose proof (IH (S j) (xCarry st) f1 ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) (fun _=>R1)) as W1.
   rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in W1.
   pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (S len) (Pnx (dP (rD k j)))) as LL.
   change (liftP (S (S len)) (dP (rD k j))) with (liftP (S len) (Pnx (dP (rD k j)))) in Lo.
   change (S (S len)) with (1+S len). refine (lin3ya8_z_xv4_state.walk_app _ _ _ (f1,3) _ lo (lo+2*S len) hi _ _ 1 _ _ _ eq_refl _ _).
   + apply R0;[lia|lia].
   + replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply W1;[replace (S j+S len) with (j+S (S len)) by lia;exact Lo|lia].
Qed.
Theorem factsX k sts : forall len j,(forall i,j<=i<j+len -> GoodX k i (sts i)) -> xFacts k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j G;[exact Logic.I|]. rewrite lin3xx7_grow.rowsX_S. cbn [xFacts]. pose proof (G j ltac:(lia)) as Gj.
 split;[exact (factX k j _ Gj)|]. split;[reflexivity|]. split;[pose proof (proj1 Gj);lia|]. apply IH. intros i I. apply G. lia.
Qed.
Lemma linkedX k sts len : forall j,(forall i,j<=i<j+len -> xCarry (sts i)=true -> S i<j+len /\ sts (S i)=Old (Reg Paid)) -> lin3xx7_pass.linked (rowsX k sts j len)=true.
Proof.
 induction len as [|len IH];intros j H;[reflexivity|]. rewrite lin3xx7_grow.rowsX_S. cbn [lin3xx7_pass.linked]. apply andb_true_intro. split;[|apply IH;intros i I E;destruct (H i ltac:(lia) E) as (A & B);split;[lia|exact B]].
 destruct (xCarry (sts j)) eqn:C;[|reflexivity]. destruct (H j ltac:(lia) C) as (A & B). destruct len as [|len];[lia|]. rewrite lin3xx7_grow.rowsX_S,B. reflexivity.
Qed.
Lemma xlast_app us vs : forall f,xlast f (us++vs)=xlast (xlast f us) vs.
Proof. induction us as [|[U st] us IH];intro f;[reflexivity|]. exact (IH _). Qed.
Lemma rowsX_app k sts j a b : rowsX k sts j (a+b)=rowsX k sts j a++rowsX k sts (j+a) b.
Proof. unfold lin3xx7_grow.rowsX. rewrite List.seq_app,List.map_app. reflexivity. Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Theorem all_states len : len+4<=k -> (exists sts,forall i,i<len -> GoodX k i (sts i)) \/ GAP_miss4 k \/ GAP_edge4 k \/ GAP_high4 k \/ (exists j,j+5<=k /\ cut_low k j).
Proof.
 assert (K8:8<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia).
 pose proof (m7 n0 z Kz) as K. pose proof (c24 n0 z Kz) as C2. induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (row_state k len K8 J C2 H) as [(st & F)|[A|[A|[A|A]]]];
  [|do 4 right;exists len;exact (conj J A)|right;left;exists len;exact (conj J A)|do 2 right;left;exists len;exact (conj (proj1 A) (conj J (proj2 A)))|do 3 right;left;exists len;exact (conj J A)].
 left. exists (fun i=>if i=?len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
Definition CleanX (sts:nat->xstate) : Prop := (forall i,i<3+z -> GoodX k i (sts i)) /\ (forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) /\ (forall j,j<3+z -> xCarry (sts j)=true -> sts (S j)=Old (Reg Paid)) /\
 rU k 0<>rM k 0 /\ topDates k.
Lemma carryX sts j : GoodX k j (sts j) -> xCarry (sts j)=true -> kindE k j=Reg Carry.
Proof. intros G E. rewrite (carry_is _ E) in G. destruct G as (_ & A & _). symmetry. exact A. Qed.
(* the top three rows never carry: the last dates are 2, 3, 1 mod 4 and the top row is tied *)
Lemma carry_low i : topDates k -> kindE k i=Reg Carry -> i<3+z -> S i<=z.
Proof.
 intros (D0 & D1 & D2 & D3 & D4) E I. pose proof (proj1 (carryE_iff n0 i) E) as ((N & P & M) & _).
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 destruct (Nat.eq_dec i z) as [->|];[lia|]. destruct (Nat.eq_dec i (S z)) as [->|];[lia|]. destruct (Nat.eq_dec i (S (S z))) as [->|];[contradiction|]. lia.
Qed.
Theorem next_all sts len : topDates k -> len<=3+z -> (forall i,i<3+z -> GoodX k i (sts i)) -> (forall j,j<len -> xCarry (sts j)=true -> sts (S j)=Old (Reg Paid)) \/ GAP_next4 k.
Proof.
 intros D Ln Gs. pose proof (m7 n0 z Kz) as K. induction len as [|len IH];[left;intros j J;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 destruct (xCarry (sts len)) eqn:Ec.
 - pose proof (carryX sts len (Gs len ltac:(lia)) Ec) as E. pose proof (proj1 (carryE_iff n0 _) E) as Cj. pose proof (carry_low len D E ltac:(lia)) as Lo. destruct (kind_dec (kindOf k (S len)) Paid) as [P|P].
   + left. intros j J H. destruct (Nat.eq_dec j len) as [->|Ne];[exact (paidX k (S len) _ K ltac:(lia) (Gs (S len) ltac:(lia)) (proj1 (kind_paid _ _) P))|exact (G j ltac:(lia) H)].
   + right. exists len. split;[lia|]. split;[exact Cj|]. split;[|intro Q;exact (P (proj2 (kind_paid _ _) Q))].
     pose proof (factX k len _ (Gs len ltac:(lia))) as F. rewrite (carry_is _ Ec) in F. cbn [xFact eFact Fact] in F. cbv zeta in F. exact (proj1 (proj2 (proj2 F))).
 - left. intros j J H. destruct (Nat.eq_dec j len) as [->|Ne];[rewrite Ec in H;discriminate H|exact (G j ltac:(lia) H)].
Qed.
Theorem clean_orX : (exists sts,CleanX sts) \/ ROWGAP4 k.
Proof.
 pose proof (m7 n0 z Kz) as K. assert (K9:9<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia). pose proof (lin3xw9_top.top_dates k K9) as D.
 destruct (all_states (3+z) ltac:(lia)) as [(sts & G)|[G|[G|[G|G]]]].
 2,3,4:right;unfold ROWGAP4;tauto.
 - assert (T:rU k 0<>rM k 0) by (pose proof (lin3xy1_near.two_far k ltac:(lia));lia).
   destruct (next_all sts (3+z) D (le_n _) G) as [A|A];[|right;unfold ROWGAP4;tauto].
   left. exists sts. split;[exact G|]. split;[intros i E I;exact (carry_low i D (carryX sts i (G i I) E) I)|]. split;[exact A|]. exact (conj T D).
 - destruct G as (j & J & [L|L]);[exfalso;exact (lin3xw9_cover.date_none k z Kz K9 (or_introl (ex_intro _ j (conj J L))))|].
   right. unfold ROWGAP4. do 4 right. exists j. exact (conj J L).
Qed.
Section States.
Variable sts : nat->xstate.
Hypothesis Cl : CleanX sts.
Local Notation rows := (rowsX k sts 0 (3+z)).
Local Notation ups := (rowsX k sts 2 (S z)).
Theorem pass_upsX : lin3xv4_entry.PassL n0 z (xrowsB k 1 false (rowsX k sts 1 (2+z))).
Proof.
 pose proof Cl as (G & N & A & _). intros R c Start.
 assert (Lk:lin3xx7_pass.linked (rowsX k sts 1 (2+z))=true) by (apply linkedX;intros i I E;pose proof (N i E ltac:(lia));split;[lia|exact (A i ltac:(lia) E)]).
 exact (lin3xx7_pass.pass_all n z (rowsX k sts 1 (2+z)) R c Kz (lin3xx7_grow.rowsX_len k sts 1 (2+z)) Lk (factsX k sts (2+z) 1 (fun i I=>G i ltac:(lia))) Start).
Qed.
Lemma headX b X : xCarry (sts 0)=false -> xrowsB k 0 b rows X=xrowB k 0 b (sts 0) (xrowsB k 1 false (rowsX k sts 1 (2+z)) X).
Proof. intro E. change (3+z) with (S (2+z)). rewrite lin3xx7_grow.rowsX_S. cbn [xrowsB]. rewrite E. reflexivity. Qed.
Lemma bareX b X : sts 0=Old (Reg Carry) -> sts 1=Old (Reg Paid) -> xrowsB k 0 b rows X=rowsRuns [rowV k 0 b Carry] (rowsRuns [rowV k 1 true Paid] (xrowsB k 2 false ups X)).
Proof. intros E P. change (3+z) with (S (S (S z))). rewrite (lin3xx7_grow.rowsX_S k sts 0),(lin3xx7_grow.rowsX_S k sts 1),E,P. reflexivity. Qed.
Theorem entry_law Sl f B : LawF k 0 Sl f -> lin3xv4_entry.PassL n0 z B -> EntryBL n0 z (fun X=>xrowB k 0 false (Law Sl f) (B X)).
Proof.
 intros Lf Ps src Start Nx. destruct (two_mapL n0 z Kz Z1 B src Ps Nx) as (mid & X & R1 & Top & Bt). destruct (two_law n0 Sl f _ mid (m7 n0 z Kz) Lf Bt) as (root & R2 & At).
 exists root,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top At)].
Qed.
Lemma tie_no : kindOf k 0<>Tie. Proof. intro H. exact (proj1 (proj2 (proj2 (proj2 Cl))) (proj1 (tie_kind _ _) H)). Qed.
Theorem clean_entryX : EntryBL n0 z (xrowsB k 0 false rows).
Proof.
 pose proof pass_upsX as Ps. pose proof Cl as (G & N & A & T & _). pose proof (m7 n0 z Kz) as K. pose proof (G 0 ltac:(lia)) as G0.
 destruct (xCarry (sts 0)) eqn:E.
 - pose proof (A 0 ltac:(lia) E) as P. pose proof (carry_is _ E) as E0. apply (ext_B n0 z _ _ (fun X=>eq_sym (bareX false X E0 P))).
   pose proof (factX k 0 _ G0) as F0. rewrite E0 in F0. pose proof (factX k 1 _ (G 1 ltac:(lia))) as F1'. rewrite P in F1'. cbn [xFact eFact] in F0,F1'.
   apply (entry_carryL n0 z Kz Z1 (xrowsB k 2 false ups) F0 F1'). change (2+z) with (S (S z)) in Ps. rewrite lin3xx7_grow.rowsX_S,P in Ps. exact Ps.
 - apply (ext_B n0 z _ _ (fun X=>eq_sym (headX false X E))). pose proof (factX k 0 _ G0) as F0. destruct (sts 0) as [s|Sl f];[|exact (entry_law Sl f _ F0 Ps)].
   destruct G0 as (_ & Es & _). subst s. cbn [xFact xrowB xCarry] in E,F0|-*. destruct (leans_dec k 0) as [L|L].
   + rewrite (kindE_lean k 0 L) in F0|-*. exact (entry_lean n0 z Kz Z1 _ F0 Ps).
   + rewrite (kindE_reg k 0 L) in F0,E|-*. cbn [eFact erowB] in F0|-*.
     apply (entry_plainL n0 z Kz Z1 _ _ (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) tie_no (fun H=>ltac:(rewrite H in E;discriminate E)) F0) Ps).
Qed.
(* THE LAST FRONT *)
Lemma last_f1X f : xlast f rows=F1.
Proof.
 destruct Cl as (G & N & A & T & (D0 & D1 & D2 & D3 & D4)). pose proof (m7 n0 z Kz) as K. replace (3+z) with (z+3) by lia. rewrite rowsX_app,xlast_app. generalize (xlast f (rowsX k sts 0 z)). intro g. rewrite Nat.add_0_l.
 change 3 with (S (S (S 0))). rewrite !lin3xx7_grow.rowsX_S. unfold lin3xx7_grow.rowsX. cbn [xlast List.seq List.map].
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 assert (Oz:sts z=Old (kindE k z)).
 { pose proof (G z ltac:(lia)) as Q. destruct (sts z) as [s|Sl g0];destruct Q as (_ & Q & _);[subst s;reflexivity|exfalso]. destruct Q as (Q1 & _ & Q2 & _). destruct D3 as [E3|E3];[lia|]. destruct E3 as (_ & E3). change (price k z<rowToll k z)%Z in Q2. lia. }
 assert (Ox:sts (S (S z))=Old (kindE k (S (S z)))).
 { pose proof (G (S (S z)) ltac:(lia)) as Q. destruct (sts (S (S z))) as [s|Sl g0];destruct Q as (_ & Q & _);[subst s;reflexivity|exfalso]. destruct Q as (Q1 & _). lia. }
 pose proof (proj1 (G z ltac:(lia))) as Ua. pose proof (proj1 (G (S z) ltac:(lia))) as Ub. pose proof (proj1 (G (S (S z)) ltac:(lia))) as Uc.
 rewrite Oz,Ox. cbn [xnext].
 assert (S0:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k z))=1) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k z) 4);pose proof (Z.div_mod (Z.of_nat (rU k z)-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k z)-9) 4 ltac:(lia));lia).
 assert (S1:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S z)))=2) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));lia).
 assert (S2:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S (S z))))=0) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S (S z))) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));lia).
 assert (M3:(Z.of_nat (rU k (S z)) mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,D1;reflexivity).
 assert (Fa:enextS g (Z.of_nat (rU k z)) (kindE k z)<>F1).
 { destruct D3 as [E3|E3];[rewrite (tie_reg k z E3)|rewrite (paid_reg k z K ltac:(lia) E3)];cbn [enextS nextS];rewrite S0;[destruct g|];discriminate. }
 assert (Fb1:forall h,h<>F1 -> xnext h (Z.of_nat (rU k (S z))) (sts (S z))=F1).
 { intros h H. pose proof (G (S z) ltac:(lia)) as Q. pose proof (factX k (S z) _ Q) as Fb. destruct (sts (S z)) as [s|Sl g0];[|exact (proj2 (proj2 Q) D1)].
   cbn [xFact] in Fb. cbn [xnext]. destruct s as [s|];[|cbn [enextS];unfold leanNext;rewrite M3;reflexivity]. pose proof (Nat.div_mod_eq (rU k (S z)) 4) as Dv. destruct s;cbn [enextS nextS];rewrite ?S1;try reflexivity.
   - destruct h;try reflexivity. exfalso. exact (H eq_refl).
   - unfold lin3xe2_num.oddFront. rewrite M3. reflexivity.
   - cbn [eFact] in Fb. destruct Fb as (_ & M4 & _). lia. }
 rewrite (Fb1 _ Fa),(tie_reg k (S (S z)) D4). cbn [enextS nextS]. rewrite S2. reflexivity.
Qed.

(* THE ROWS, row two's walk given *)
Theorem clean_rowsX b f : RX k 0 b (sts 0) f -> RowsL n0 z f (xrowsB k 0 b rows).
Proof.
 intros Rw. pose proof Cl as (G & N & A & _). pose proof (m7 n0 z Kz) as K.
 assert (Fs:xFacts k 0 rows) by (apply factsX;intros i I;apply G;lia).
 pose proof (rowsX_walk k sts K (3+z) 0 b f ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i _ I E=>A i ltac:(lia) E) (fun _=>Rw)) as W.
 rewrite (last_f1X f) in W. exists (xrowsG k 0 b rows),3. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (xgrow n0 rows K 0 b Fs) as Gr. rewrite lin3xx7_grow.rowsX_len in Gr. pose proof (lin3xx7_grow.grow_all n0 z sts b Kz Z1 (c24 n0 z Kz) N) as Sm. lia.
 - intros lo hi Lo Hi. change (10+Z.of_nat 0)%Z with 10%Z in W. change (dP (rD k 0)) with (Pnx (lin3e223_place.upperP k)) in W.
   apply W;[rewrite (lin3i48_shape.scale_top k z);replace (10+Z.of_nat (0+(3+z)))%Z with (13+Z.of_nat z)%Z by lia;exact Lo|lia].
Qed.
(* row two once more *)
Theorem againX : C mod 4=3 -> forall X,again k (xrowsB k 0 false rows X) (xrowsB k 0 true rows X).
Proof.
 intros M Y. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. pose proof Cl as (G & N & A & T & _). pose proof (G 0 ltac:(lia)) as G0. pose proof (factX k 0 _ G0) as F0.
 destruct (xCarry (sts 0)) eqn:E.
 - pose proof (A 0 ltac:(lia) E) as P. pose proof (carry_is _ E) as E0. rewrite !(bareX _ Y E0 P). rewrite E0 in F0. exact (carry_again n0 z Kz _ M F0).
 - rewrite !(headX _ Y E). destruct (sts 0) as [s|Sl f];[|exact (law_again n0 Sl f _ K F0)].
   destruct G0 as (_ & Es & _). subst s. cbn [xFact xrowB xCarry] in E,F0|-*. destruct (leans_dec k 0) as [L|L].
   + rewrite (kindE_lean k 0 L) in F0|-*. exact (lean_again n0 z Kz Z1 _ F0).
   + rewrite (kindE_reg k 0 L) in F0,E|-*. cbn [eFact erowB] in F0|-*. assert (Nc:kindOf k 0<>Carry) by (intro H;rewrite H in E;discriminate E).
     exact (plain_again n0 z Kz _ _ _ M ltac:(lia) (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) tie_no Nc F0) (lin3ya6_rows.raised_law n0 z Kz Z1 (kindOf k 0) M tie_no Nc F0)).
Qed.
Theorem raiseX : raisedOK k 0 -> RX k 0 true (sts 0) FE.
Proof.
 intro Rs. pose proof (m7 n0 z Kz) as K. pose proof Cl as (G & _). pose proof (G 0 ltac:(lia)) as G0. pose proof (factX k 0 _ G0) as F0.
 generalize dependent (sts 0). intros st G0 F0. destruct st as [s|Sl f].
 2:{ cbn [xFact] in F0. apply rx_law. exact F0. intros _. split. exact Rs. discriminate. }
 destruct G0 as (_ & Es & Gd). subst s. apply rx_old. cbn [xFact] in F0. destruct (leans_dec k 0) as [L|L];[apply (lin3xy0_row.rw_lean_any k 0 K ltac:(lia) FE Gd L Rs);discriminate|].
 pose proof (kindE_reg k 0 L) as E. destruct (kind_dec (kindOf k 0) Paid) as [P|P].
 - apply (lin3xy0_row.rw_tall k 0 K ltac:(lia) FE Gd);[rewrite E,P;reflexivity|exact Rs|discriminate].
 - rewrite E in F0. cbn [eFact] in F0. pose proof tie_no as T1.
   assert (Ls:lin3ya6_gone.lowS (kindOf k 0)=true) by (unfold kindOf in P,T1|-*;destruct (rU k 0=?rM k 0);[exfalso;exact (T1 eq_refl)|];destruct (rowToll k 0<=?price k 0)%Z;[exfalso;exact (P eq_refl)|];destruct (Nat.odd (rU k 0));[reflexivity|];destruct (rU k 0 mod 4=?2);reflexivity).
   exact (rw_link k 0 true FE _ E (lin3ya6_gone.raise_low k 0 K ltac:(lia) (kindOf k 0) _ FE Ls F0 eq_refl Rs ltac:(discriminate))).
Qed.
End States.
Theorem rows_cover4 : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ ROWGAP4 k.
Proof.
 destruct clean_orX as [(sts & Cl)|G];[left|right;exact G]. exists (xrowsB k 0 false (rowsX k sts 0 (3+z))). split;[exact (clean_entryX sts Cl)|]. intro f. apply (clean_rowsX sts Cl false f).
 apply rx_plain;[exact (m7 n0 z Kz)|pose proof (m7 n0 z Kz);lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: row two's deadline raised by one *)
Theorem rows_cover_again4 : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ ROWGAP4 k.
Proof.
 intros M X. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_orX as [(sts & Cl)|G];[left|right;exact G].
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs.
 exists (xrowsB k 0 false (rowsX k sts 0 (3+z))),(xrowsB k 0 true (rowsX k sts 0 (3+z))).
 split;[exact (with_again n0 z _ _ (clean_entryX sts Cl) (againX sts Cl M))|exact (clean_rowsX sts Cl true FE (raiseX sts Cl Rs))].
Qed.
End Cover.
