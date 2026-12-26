(* lin3xz2_cover (stage lin3xz2): THE ROWS COVER WITHOUT GAP_next5.
     wide_up   : the row above a wide carrying row, untied or tied, takes the extra visit and its raised runs read from FE (RowUp).  k >= 9.
     untied_up, tied_up : the two halves, the row an argument, no ledger of a level kind (the child can use them).
     ROWGAPZ k = GAP_miss4 k \/ GAP_edge4 k;   rows_coverZ, rows_coverZ_again : arrival and rows for every root, or ROWGAPZ.
   rowsZ_walk, linkedZ and Section States are the text of lin3xy4_cover with "date < deadline" above a carrying row replaced by CarryOK; its other lemmas are imported.  Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz2_num lin3xz2_row lin3xz2_tie lin3xz2_pass lin3xy4_cut lin3xy4_pass lin3xy4_raise lin3xy4_state lin3xy4_rows lin3xy4_gate lin3xy4_grow lin3xy4_cell lin3h78_wide lin3w11_rows lin3xx7_cover lin3xi2_spent lin3xi2_seed lin3xi2_visit lin3e786_test lin3i49_final lin3f34_rows lin3xy1_near lin3xx7_law lin3xx7_pass lin3xy4_grow lin3xw3_cover lin3xw9_cover lin3xw9_top lin3xw4_row lin3xw4b_row lin3xu2_core lin3e772_index lin3ya8_z_xv4_entry lin3xw4b_cover lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_cover lin3xy4_state lin3xy4_cover.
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
(* A ROW ABOVE A CARRYING ROW: it takes the extra visit, and its runs one date later read from FE *)
Definition RowUp k j (st:xstate) : Prop := lin3xz2_pass.Raises k j st /\ RX k j true st FE.
Definition CarryOK k i (sts:nat->xstate) : Prop := RowUp k (S i) (sts (S i)) /\ forall f U,xnext f U (sts i)=FE.
Theorem untied_up k j st : 7<=k -> j+4<=k -> GoodY k j st -> raisedOK k j -> Untied k j -> RowUp k j st.
Proof. intros K J G Rs Un. split;[intro T;exact (raise_x k j st T K J Un (factY k j st G))|exact (rx_raise k j st FE K J G Un Rs ltac:(discriminate))]. Qed.
Theorem tied_up k j st : 7<=k -> j+4<=k -> 2<=j -> GoodY k j st -> raisedOK k j -> rU k j=rM k j -> (lin3e227_upper.tollL (dP (rD k j))<=lin3e570_row.rowPrice (rD k j) (rR k j) (rU k j))%Z -> RowUp k j st.
Proof.
 intros K J J2 (U13 & G) Rs Te Pd. destruct st as [s|c Bd nx];[|exfalso;pose proof (proj1 (proj1 G));lia].
 destruct G as (Es & _). subst s. split.
 - intro T. rewrite (tie_reg k j Te). apply (lin3xz2_row.tie_visit k j K J J2 Te). rewrite <-Te. exact Pd.
 - apply rx_old. exact (lin3xz2_tie.tie_reads k j K J J2 Te U13 Pd Rs).
Qed.
Theorem wide_up n0 j st : let k:=level (S n0) in 9<=k -> S j+4<=k -> lin3xy4_gate.wideRow k j -> GoodY k (S j) st -> RowUp k (S j) st.
Proof.
 intros k K J W G. assert (K7:7<=k) by lia. pose proof (lin3xy4_rows.wide_raises n0 j K7 ltac:(fold k;lia) W J) as Rs. pose proof W as ((_ & Jm & _) & M4 & _). assert (Lt:rU k j<rM k j) by lia.
 destruct (Nat.eq_dec (rU k (S j)) (rM k (S j))) as [E|E];[|exact (untied_up k (S j) st K7 J G Rs ltac:(pose proof (date_le k (S j) K7);lia))].
 destruct j as [|j];[exfalso;pose proof (lin3xz2_num.three_free k K M4 Lt);lia|].
 exact (tied_up k (S (S j)) st K7 J ltac:(lia) G Rs E (lin3xz2_num.tie_pays k (S j) K7 J M4 Lt E)).
Qed.
Theorem rowsZ_walk k sts : 7<=k -> forall len j b f,j+len+3<=k -> (forall i,j<=i<j+len -> GoodY k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> CarryOK k i sts) -> (0<len -> RX k j b (sts j) f) ->
 forall lo hi,Z.to_nat (10+Z.of_nat (j+len)-536870912)+(liftP len (dP (rD k j))+39)<=lo -> hi+xrowsG k j b (rowsX k sts j len)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (xlast f (rowsX k sts j len),3) lo hi (xrowsG k j b (rowsX k sts j len)) len (xrowsB k j b (rowsX k sts j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f Ln G Ca Rw lo hi Lo Hi;[exact (lin3ya8_z_xv4_state.walk_none _ _ _ _ _)|].
 rewrite lin3xy4_grow.rowsX_S in Hi|-*. cbn [xrowsG xrowsB xlast] in Hi|-*. set (st:=sts j) in *. set (f1:=xnext f (Z.of_nat (rU k j)) st) in *.
 pose proof (Rw ltac:(lia)) as R0. unfold RX in R0. fold f1 in R0.
 destruct len as [|len].
 - unfold lin3xy4_grow.rowsX in *. cbn [List.seq List.map xrowsG xrowsB xlast lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. apply R0;[lia|exact Hi].
 - assert (R1:RX k (S j) (xCarry st) (sts (S j)) f1).
   { destruct (xCarry st) eqn:Ec;[|exact (rx_plain k (S j) _ f1 K ltac:(lia) (G (S j) ltac:(lia)))].
     destruct (Ca j (le_n _) ltac:(lia) Ec) as ((_ & P1) & Fr). unfold f1,st. rewrite Fr. exact P1. }
   pose proof (IH (S j) (xCarry st) f1 ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) (fun _=>R1)) as W1.
   rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in W1.
   pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (S len) (Pnx (dP (rD k j)))) as LL.
   change (liftP (S (S len)) (dP (rD k j))) with (liftP (S len) (Pnx (dP (rD k j)))) in Lo.
   change (S (S len)) with (1+S len). refine (lin3ya8_z_xv4_state.walk_app _ _ _ (f1,3) _ lo (lo+2*S len) hi _ _ 1 _ _ _ eq_refl _ _).
   + apply R0;[lia|lia].
   + replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply W1;[replace (S j+S len) with (j+S (S len)) by lia;exact Lo|lia].
Qed.
Lemma linkedZ k sts len : forall j,(forall i,j<=i<j+len -> xCarry (sts i)=true -> S i<j+len /\ CarryOK k i sts) -> lin3xz2_pass.linked k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j H;[exact Logic.I|]. rewrite lin3xy4_grow.rowsX_S. cbn [lin3xz2_pass.linked]. split;[|apply IH;intros i I E;destruct (H i ltac:(lia) E) as (A & B);split;[lia|exact B]].
 intro C. destruct (H j ltac:(lia) C) as (A & (B & _) & _). destruct len as [|len];[lia|]. rewrite lin3xy4_grow.rowsX_S. exact B.
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Definition ROWGAPZ (k:nat) : Prop := GAP_miss4 k \/ GAP_edge4 k.
Definition CleanZ (sts:nat->xstate) : Prop := (forall i,i<3+z -> GoodY k i (sts i)) /\ (forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) /\ (forall j,j<3+z -> xCarry (sts j)=true -> CarryOK k j sts) /\
 rU k 0<>rM k 0 /\ topDates k.
(* every carrying state in the one form of lin3xy4_rows.any_wide, whose exit front is FE *)
Definition plainC (sts:nat->xstate) (i:nat) : xstate := if xCarry (sts i) then Any true (lin3xy4_rows.wideBody n0 i) (fun _=>FE) else sts i.
Lemma plainC_carry sts i : xCarry (plainC sts i)=xCarry (sts i). Proof. unfold plainC. destruct (xCarry (sts i)) eqn:E;[reflexivity|exact E]. Qed.
Lemma plainC_good sts i : i+5<=k -> GoodY k i (sts i) -> GoodY k i (plainC sts i).
Proof.
 intros I G. unfold plainC. destruct (xCarry (sts i)) eqn:E;[|exact G]. pose proof (carryY n0 sts i G E) as W. destruct G as (U13 & _). split;[exact U13|].
 split;[exact (lin3xy4_rows.any_wide n0 i ltac:(lia) I W)|]. split;[exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 W))))))|intros _;exact W].
Qed.
Theorem clean_orZ : (exists sts,CleanZ sts) \/ ROWGAPZ k.
Proof.
 pose proof (m7 n0 z Kz) as K. assert (K9:9<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia). pose proof (lin3xw9_top.top_dates k K9) as D.
 destruct (all_statesY n0 z Kz Z1 Rg (3+z) ltac:(lia)) as [(sts & G0)|G];[|right;exact G].
 assert (T:rU k 0<>rM k 0) by (pose proof (lin3xy1_near.two_far k ltac:(lia));lia).
 assert (G:forall i,i<3+z -> GoodY k i (plainC sts i)) by (intros i I;exact (plainC_good sts i ltac:(lia) (G0 i I))).
 assert (N:forall i,xCarry (plainC sts i)=true -> i<3+z -> S i<=z) by (intros i E I;exact (low_carry n0 z Kz Z1 Rg i D (carryY n0 _ i (G i I) E) I)).
 left. exists (plainC sts). split;[exact G|]. split;[exact N|]. split;[|exact (conj T D)].
 intros j J E. pose proof (N j E J) as Lo. split;[exact (wide_up n0 j _ K9 ltac:(lia) (carryY n0 _ j (G j J) E) (G (S j) ltac:(lia)))|].
 intros f U. rewrite plainC_carry in E. unfold plainC. rewrite E. reflexivity.
Qed.
Section States.
Variable sts : nat->xstate.
Hypothesis Cl : CleanZ sts.
Local Notation rows := (rowsX k sts 0 (3+z)).
Local Notation ups := (rowsX k sts 2 (S z)).
Theorem pass_upsX : lin3xv4_entry.PassL n0 z (xrowsB k 1 false (rowsX k sts 1 (2+z))).
Proof.
 pose proof Cl as (G & N & A & _). intros R c Start.
 assert (Lk:lin3xz2_pass.linked k 1 (rowsX k sts 1 (2+z))) by (apply linkedZ;intros i I E;pose proof (N i E ltac:(lia));split;[lia|exact (A i ltac:(lia) E)]).
 exact (lin3xz2_pass.pass_all n z (rowsX k sts 1 (2+z)) R c Kz (lin3xy4_grow.rowsX_len k sts 1 (2+z)) Lk (factsX k sts (2+z) 1 (fun i I=>G i ltac:(lia))) Start).
Qed.
Lemma headX b X : xrowsB k 0 b rows X=xrowB k 0 b (sts 0) (xrowsB k 1 (xCarry (sts 0)) (rowsX k sts 1 (2+z)) X).
Proof. change (3+z) with (S (2+z)). rewrite lin3xy4_grow.rowsX_S. reflexivity. Qed.
Theorem entry_any c Bd nx us : AnyF k 0 c Bd nx -> (c=true -> match us with (_,s)::_ => lin3xz2_pass.Raises k 1 s | nil => False end) -> lin3xv4_entry.PassL n0 z (xrowsB k 1 false us) ->
 EntryBL n0 z (fun X=>Bd false (xrowsB k 1 c us X)).
Proof.
 intros Lf Ab Ps src Start Nx. pose proof (m7 n0 z Kz) as K. destruct (two_mapL n0 z Kz Z1 _ src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (two_site n0 c Bd nx _ _ mid K Lf (lin3xz2_pass.next_walk k 0 c us X Ab) Bt) as (root & R2 & At).
 exists root,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top At)].
Qed.
Lemma tie_no : kindOf k 0<>Tie. Proof. intro H. exact (proj1 (proj2 (proj2 (proj2 Cl))) (proj1 (tie_kind _ _) H)). Qed.
Theorem clean_entryX : EntryBL n0 z (xrowsB k 0 false rows).
Proof.
 pose proof pass_upsX as Ps. pose proof Cl as (G & N & A & T & _). pose proof (m7 n0 z Kz) as K. pose proof (G 0 ltac:(lia)) as G0.
 apply (ext_B n0 z _ _ (fun X=>eq_sym (headX false X))). pose proof (factY k 0 _ G0) as F0. pose proof (fun E=>A 0 ltac:(lia) E) as A0. destruct (sts 0) as [s|c Bd nx].
 - destruct G0 as (_ & Es & _). subst s. destruct F0 as (F0 & Nc). cbn [xrowB xCarry]. destruct (leans_dec k 0) as [L|L].
   + rewrite (kindE_lean k 0 L) in F0|-*. exact (entry_lean n0 z Kz Z1 _ F0 Ps).
   + rewrite (kindE_reg k 0 L) in F0,Nc|-*. cbn [eFact erowB] in F0|-*.
     apply (entry_plainL n0 z Kz Z1 _ _ (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) tie_no (fun H=>Nc (f_equal Reg H)) F0) Ps).
 - cbn [xrowB xCarry] in A0|-*. apply (entry_any c Bd nx (rowsX k sts 1 (2+z)) F0);[|exact Ps].
   intro E. change (2+z) with (S (S z)). rewrite lin3xy4_grow.rowsX_S. exact (proj1 (proj1 (A0 E))).
Qed.
(* THE LAST FRONT *)
Lemma last_f1X f : xlast f rows=F1.
Proof.
 destruct Cl as (G & N & A & T & (D0 & D1 & D2 & D3 & D4)). pose proof (m7 n0 z Kz) as K. replace (3+z) with (z+3) by lia. rewrite rowsX_app,xlast_app. generalize (xlast f (rowsX k sts 0 z)). intro g. rewrite Nat.add_0_l.
 change 3 with (S (S (S 0))). rewrite !lin3xy4_grow.rowsX_S. unfold lin3xy4_grow.rowsX. cbn [xlast List.seq List.map].
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 assert (Oz:sts z=Old (kindE k z)).
 { pose proof (G z ltac:(lia)) as Q. destruct (sts z) as [s|c Bd g0];destruct Q as (_ & Q & Q2);[subst s;reflexivity|exfalso]. pose proof (proj1 Q) as Q1. destruct Q2 as (Q2 & _). destruct D3 as [E3|E3];[lia|]. destruct E3 as (_ & E3). lia. }
 assert (Ox:sts (S (S z))=Old (kindE k (S (S z)))).
 { pose proof (G (S (S z)) ltac:(lia)) as Q. destruct (sts (S (S z))) as [s|c Bd g0];destruct Q as (_ & Q & _);[subst s;reflexivity|exfalso]. pose proof (proj1 Q). lia. }
 pose proof (proj1 (G z ltac:(lia))) as Ua. pose proof (proj1 (G (S z) ltac:(lia))) as Ub. pose proof (proj1 (G (S (S z)) ltac:(lia))) as Uc.
 rewrite Oz,Ox. cbn [xnext].
 assert (S0:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k z))=1) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k z) 4);pose proof (Z.div_mod (Z.of_nat (rU k z)-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k z)-9) 4 ltac:(lia));lia).
 assert (S1:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S z)))=2) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));lia).
 assert (S2:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S (S z))))=0) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S (S z))) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));lia).
 assert (M3:(Z.of_nat (rU k (S z)) mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,D1;reflexivity).
 assert (Fa:enextS g (Z.of_nat (rU k z)) (kindE k z)<>F1).
 { destruct D3 as [E3|E3];[rewrite (tie_reg k z E3)|rewrite (paid_reg k z K ltac:(lia) E3)];cbn [enextS nextS];rewrite S0;[destruct g|];discriminate. }
 assert (Fb1:forall h,h<>F1 -> xnext h (Z.of_nat (rU k (S z))) (sts (S z))=F1).
 { intros h H. pose proof (G (S z) ltac:(lia)) as Q. pose proof (factY k (S z) _ Q) as Fb. destruct (sts (S z)) as [s|c Bd g0];[|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fb)))))) D1 h H)].
   destruct Fb as (Fb & _). cbn [xnext]. destruct s as [s|];[|cbn [enextS];unfold leanNext;rewrite M3;reflexivity]. pose proof (Nat.div_mod_eq (rU k (S z)) 4) as Dv. destruct s;cbn [enextS nextS];rewrite ?S1;try reflexivity.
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
 pose proof (rowsZ_walk k sts K (3+z) 0 b f ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i _ I E=>A i ltac:(lia) E) (fun _=>Rw)) as W.
 rewrite (last_f1X f) in W. exists (xrowsG k 0 b rows),3. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (xgrow n0 rows K 0 b Fs) as Gr. rewrite lin3xy4_grow.rowsX_len in Gr. pose proof (lin3xy4_grow.grow_all n0 z sts b Kz Z1 (c24 n0 z Kz) N) as Sm. lia.
 - intros lo hi Lo Hi. change (10+Z.of_nat 0)%Z with 10%Z in W. change (dP (rD k 0)) with (Pnx (lin3e223_place.upperP k)) in W.
   apply W;[rewrite (lin3i48_shape.scale_top k z);replace (10+Z.of_nat (0+(3+z)))%Z with (13+Z.of_nat z)%Z by lia;exact Lo|lia].
Qed.
(* row two once more *)
Theorem againX : C mod 4=3 -> forall X,again k (xrowsB k 0 false rows X) (xrowsB k 0 true rows X).
Proof.
 intros M Y. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. pose proof Cl as (G & N & A & T & _). pose proof (G 0 ltac:(lia)) as G0. pose proof (factY k 0 _ G0) as F0.
 rewrite !(headX _ Y). destruct (sts 0) as [s|c Bd nx].
 2:{ destruct F0 as (_ & _ & _ & R & _). eexists. eexists. split;[exact (R _)|reflexivity]. }
 destruct G0 as (_ & Es & _). subst s. destruct F0 as (F0 & Nc). cbn [xrowB xCarry]. destruct (leans_dec k 0) as [L|L].
 - rewrite (kindE_lean k 0 L) in F0|-*. exact (lean_again n0 z Kz Z1 _ F0).
 - rewrite (kindE_reg k 0 L) in F0,Nc|-*. cbn [eFact erowB] in F0|-*. assert (Nc':kindOf k 0<>Carry) by (intro H;exact (Nc (f_equal Reg H))).
   exact (plain_again n0 z Kz _ _ _ M ltac:(lia) (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) tie_no Nc' F0) (lin3ya6_rows.raised_law n0 z Kz Z1 (kindOf k 0) M tie_no Nc' F0)).
Qed.
Theorem raiseX : raisedOK k 0 -> RX k 0 true (sts 0) FE.
Proof.
 intro Rs. pose proof (m7 n0 z Kz) as K. pose proof Cl as (G & _ & _ & T & _). apply (rx_raise k 0 _ FE K ltac:(lia) (G 0 ltac:(lia)));[pose proof (date_le k 0 K);lia|exact Rs|discriminate].
Qed.
End States.
Theorem rows_coverZ : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ ROWGAPZ k.
Proof.
 destruct clean_orZ as [(sts & Cl)|G];[left|right;exact G]. exists (xrowsB k 0 false (rowsX k sts 0 (3+z))). split;[exact (clean_entryX sts Cl)|]. intro f. apply (clean_rowsX sts Cl false f).
 apply rx_plain;[exact (m7 n0 z Kz)|pose proof (m7 n0 z Kz);lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: row two's deadline raised by one *)
Theorem rows_coverZ_again : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ ROWGAPZ k.
Proof.
 intros M X. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_orZ as [(sts & Cl)|G];[left|right;exact G].
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs.
 exists (xrowsB k 0 false (rowsX k sts 0 (3+z))),(xrowsB k 0 true (rowsX k sts 0 (3+z))).
 split;[exact (with_again n0 z _ _ (clean_entryX sts Cl) (againX sts Cl M))|exact (clean_rowsX sts Cl true FE (raiseX sts Cl Rs))].
Qed.
End Cover.
