(* lin3ze1_cover (stage lin3ze1; lin3xz1_cover by work/lin3ze1/gen.py, replaces it): THE ROWS COVER WITHOUT THE CLAUSE "ROW ABOVE TIED -> EXIT FE".
     tnext      : lin3xz1_state.xnext, but a TIED row with its deadline raised leaves on frontOf (lin3ze1_read.tieNx), whatever front it is entered on;
     GoodT k j st : the state st fits row j;  a carrying state has date 0 mod 4 and NO condition on the row above;   good_t : lin3xz1_cover.GoodW gives GoodT.
     up_any     : the row above a carrying row, tied or not, takes the extra visit and its raised runs read from every front the carrying row leaves.  k >= 9.
     rows_cover, rows_cover_again : for any Gap with "every row j + 5 <= k has a state or Gap k j".   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ze1_read lin3xz1_cover lin3xz2_num lin3xz2_row lin3xz2_tie lin3xz1_pass lin3xy4_cut lin3xy4_pass lin3xy4_raise lin3xz1_state lin3xy4_rows lin3xy4_gate lin3xz1_grow lin3xy4_cell lin3h78_wide lin3w11_rows lin3xx7_cover lin3xi2_spent lin3xi2_seed lin3xi2_visit lin3e786_test lin3i49_final lin3f34_rows lin3xy1_near lin3xx7_law lin3xx7_pass lin3xz1_grow lin3xw3_cover lin3xw9_cover lin3xw9_top lin3xw4_row lin3xw4b_row lin3xu2_core lin3e772_index lin3ya8_z_xv4_entry lin3xw4b_cover lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_cover lin3xz1_state.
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
Local Notation rowsX := lin3xz1_grow.rowsX.
Local Notation rowDate := lin3xw4_row.rowDate.
Local Notation Untied k j := (rU k j<rM k j).
Lemma date_le k j : 7<=k -> rU k j<=rM k j. Proof. intro K. exact (proj1 (lin3xu0_row.date_stop k j K)). Qed.
Lemma tied_kind k j : Untied k j -> kindOf k j<>Tie. Proof. intros L H. pose proof (proj1 (tie_kind _ _) H). lia. Qed.
(* THE EXIT OF A ROW *)
Definition tnext (b:bool) (f:lin3f27_link.front) (U:Z) (st:xstate) : lin3f27_link.front := match st with Old (Reg Tie) => lin3ze1_read.tieNx (lin3w48_c_w12_level.slotOf U) b f | _ => xnext b f U st end.
Lemma tnext_plain f U st : tnext false f U st=xnext false f U st. Proof. destruct st as [[s|]|c Bd nx];[destruct s|..];reflexivity. Qed.
Lemma tnext_untied b f U st : st<>Old (Reg Tie) -> tnext b f U st=xnext b f U st. Proof. intro N. destruct st as [[s|]|c Bd nx];[destruct s|..];try reflexivity. destruct (N eq_refl). Qed.
Fixpoint tlast (b:bool) (f:lin3f27_link.front) (us:list (Z*xstate)) : lin3f27_link.front := match us with nil => f | (U,st)::us' => tlast (xCarry st) (tnext b f U st) us' end.
(* ONE ROW AND ITS STATE *)
Definition GoodT k j (st:xstate) : Prop := 13<=rU k j /\ match st with Old s => s=kindE k j /\ GoodE k j /\ s<>Reg Carry
 | Any c Bd nx => AnyF k j c Bd nx /\ (price k j<rowToll k j)%Z /\ (c=true -> rU k j mod 4=0) end.
Lemma good_t k j st : lin3xz1_cover.GoodW k j st -> GoodT k j st.
Proof. intros (A & G). split;[exact A|]. destruct st as [s|c Bd nx];[exact G|]. destruct G as (B & C & D). split;[exact B|]. split;[exact C|]. intro E. exact (proj1 (D E)). Qed.
Lemma factY k j st : GoodT k j st -> xFact k j st.
Proof. intros (_ & G). destruct st as [s|c Bd nx];[destruct G as (E & G & N);subst s;exact (conj (proj1 (proj2 (proj2 G))) N)|exact (proj1 G)]. Qed.
Definition RX (k j:nat) (b:bool) (st:xstate) (f:lin3f27_link.front) : Prop := forall lo hi,Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+xrowG k j b st+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (tnext b f (Z.of_nat (rU k j)) st,3) lo hi (xrowG k j b st) 1 (xrowB k j b st).
Lemma rx_old k j b f : RW k j b f -> b=false \/ rU k j<>rM k j -> RX k j b (Old (kindE k j)) f.
Proof.
 intros R H lo hi Lo Hi. assert (E:tnext b f (Z.of_nat (rU k j)) (Old (kindE k j))=xnext b f (Z.of_nat (rU k j)) (Old (kindE k j))).
 { destruct H as [->|N];[apply tnext_plain|]. apply tnext_untied. intro H. injection H as H. unfold kindE in H. destruct (leanb k j);[discriminate H|]. injection H as H. exact (N (proj1 (tie_kind _ _) H)). }
 rewrite E. exact (R lo hi Lo Hi).
Qed.
Lemma rx_any k j b c Bd nx f : AnyF k j c Bd nx -> (b=true -> raisedOK k j /\ f<>FV) -> RX k j b (Any c Bd nx) f.
Proof. intros (_ & _ & _ & _ & W & _) Rs lo hi Lo Hi. exact (W b f lo hi Rs Lo Hi). Qed.
Lemma rx_plain k j st f : 7<=k -> j+4<=k -> GoodT k j st -> RX k j false st f.
Proof. intros K J G. destruct st as [s|c Bd nx];destruct G as (_ & A & G);[subst s;exact (rx_old _ _ _ _ (rw_plain k j f K J (proj1 G)) (or_introl eq_refl))|apply (rx_any k j false c Bd nx f A);discriminate]. Qed.
(* the rows of any untied state with its deadline raised by one *)
Theorem rx_raise k j st f : 7<=k -> j+4<=k -> GoodT k j st -> Untied k j -> raisedOK k j -> f<>FV -> RX k j true st f.
Proof.
 intros K J G0 Un Rs Nf. pose proof (factY k j _ G0) as F0. destruct st as [s|c Bd nx];[|exact (rx_any k j true c Bd nx f F0 (fun _=>conj Rs Nf))].
 destruct G0 as (_ & Es & Gd & _). subst s. apply rx_old;[|right;clear -Un;lia]. destruct F0 as (F0 & Nc). destruct (leans_dec k j) as [L|L];[exact (lin3xy0_row.rw_lean_any k j K J f Gd L Rs Nf)|].
 pose proof (kindE_reg k j L) as E. destruct (kind_dec (kindOf k j) Paid) as [P|P].
 - apply (lin3xy0_row.rw_tall k j K J f Gd);[rewrite E,P;reflexivity|exact Rs|exact Nf].
 - rewrite E in F0,Nc. cbn [eFact] in F0. pose proof (tied_kind k j Un) as T1.
   assert (Ls:lin3ya6_gone.lowS (kindOf k j)=true) by (unfold kindOf in P,T1|-*;destruct (rU k j=?rM k j);[exfalso;exact (T1 eq_refl)|];destruct (rowToll k j<=?price k j)%Z;[exfalso;exact (P eq_refl)|];destruct (Nat.odd (rU k j));[reflexivity|];destruct (rU k j mod 4=?2);reflexivity).
   exact (rw_link k j true f _ E (lin3ya6_gone.raise_low k j K J (kindOf k j) _ f Ls F0 eq_refl Rs Nf)).
Qed.
Theorem factsX k sts : forall len j,(forall i,j<=i<j+len -> GoodT k i (sts i)) -> xFacts k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j G;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [xFacts]. pose proof (G j ltac:(lia)) as Gj.
 split;[exact (factY k j _ Gj)|]. split;[reflexivity|]. split;[pose proof (proj1 Gj);lia|]. apply IH. intros i I. apply G. lia.
Qed.
Lemma tlast_app us vs : forall b f,exists b1 f1,tlast b f (us++vs)=tlast b1 f1 vs.
Proof. induction us as [|[U st] us IH];intros b f;[exists b,f;reflexivity|]. exact (IH _ _). Qed.
Lemma rowsX_app k sts j a b : rowsX k sts j (a+b)=rowsX k sts j a++rowsX k sts (j+a) b.
Proof. unfold lin3xz1_grow.rowsX. rewrite List.seq_app,List.map_app. reflexivity. Qed.
(* THE ROW ABOVE A CARRYING ROW *)
Definition CarryOK k i (sts:nat->xstate) : Prop := lin3xz1_pass.Raises k (S i) (sts (S i)) /\ forall b f,RX k (S i) true (sts (S i)) (tnext b f (Z.of_nat (rU k i)) (sts i)).
Theorem up_any k j sts : 9<=k -> S j+4<=k -> GoodT k j (sts j) -> xCarry (sts j)=true -> GoodT k (S j) (sts (S j)) -> CarryOK k j sts.
Proof.
 intros K J G0 Ec G. assert (K7:7<=k) by lia. unfold CarryOK. destruct (sts j) as [s|c Bd nx];[discriminate Ec|]. cbn [xCarry] in Ec. subst c. destruct G0 as (_ & A & _ & B). pose proof (B eq_refl) as M4.
 pose proof (proj1 A) as Lt. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A))))) eq_refl) as (Rs & Nv). cbn [tnext xnext].
 destruct (Nat.eq_dec (rU k (S j)) (rM k (S j))) as [E|E].
 2:{ assert (Un:Untied k (S j)) by (pose proof (date_le k (S j) K7);lia). split;[intro T;exact (raise_x k (S j) _ T K7 J Un (factY k (S j) _ G))|intros b f;exact (rx_raise k (S j) _ _ K7 J G Un Rs (Nv b f))]. }
 destruct j as [|j];[exfalso;pose proof (lin3xz2_num.three_free k K M4 Lt);lia|].
 pose proof (lin3xz2_num.tie_pays k (S j) K7 J M4 Lt E) as Pd. destruct G as (U13 & G). destruct (sts (S (S j))) as [s|c Bd' nx'];[|exfalso;pose proof (proj1 (proj1 G));lia].
 destruct G as (Es & _). subst s. split.
 - intro T. rewrite (tie_reg k (S (S j)) E). apply (lin3xz2_row.tie_visit k (S (S j)) K7 J ltac:(lia) E). rewrite <-E. exact Pd.
 - intros b f lo hi Lo Hi. rewrite (tie_reg k (S (S j)) E) in Hi|-*. exact (lin3ze1_read.tie_reads_any k (S (S j)) (nx b f) lo hi K7 J ltac:(lia) E U13 Pd Rs (Nv b f) Lo Hi).
Qed.
Theorem rowsW_walk k sts : 7<=k -> forall len j b f,j+len+3<=k -> (forall i,j<=i<j+len -> GoodT k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> CarryOK k i sts) -> (0<len -> RX k j b (sts j) f) ->
 forall lo hi,Z.to_nat (10+Z.of_nat (j+len)-536870912)+(liftP len (dP (rD k j))+39)<=lo -> hi+xrowsG k j b (rowsX k sts j len)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (tlast b f (rowsX k sts j len),3) lo hi (xrowsG k j b (rowsX k sts j len)) len (xrowsB k j b (rowsX k sts j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f Ln G Ca Rw lo hi Lo Hi;[exact (lin3ya8_z_xv4_state.walk_none _ _ _ _ _)|].
 rewrite lin3xz1_grow.rowsX_S in Hi|-*. cbn [xrowsG xrowsB tlast] in Hi|-*. set (st:=sts j) in *. set (f1:=tnext b f (Z.of_nat (rU k j)) st) in *.
 pose proof (Rw ltac:(lia)) as R0. unfold RX in R0. fold f1 in R0.
 destruct len as [|len].
 - unfold lin3xz1_grow.rowsX in *. cbn [List.seq List.map xrowsG xrowsB tlast lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. apply R0;[lia|exact Hi].
 - assert (R1:RX k (S j) (xCarry st) (sts (S j)) f1).
   { destruct (xCarry st) eqn:Ec;[|exact (rx_plain k (S j) _ f1 K ltac:(lia) (G (S j) ltac:(lia)))].
     destruct (Ca j (le_n _) ltac:(lia) Ec) as (_ & P1). exact (P1 b f). }
   pose proof (IH (S j) (xCarry st) f1 ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) (fun _=>R1)) as W1.
   rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in W1.
   pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (S len) (Pnx (dP (rD k j)))) as LL.
   change (liftP (S (S len)) (dP (rD k j))) with (liftP (S len) (Pnx (dP (rD k j)))) in Lo.
   change (S (S len)) with (1+S len). refine (lin3ya8_z_xv4_state.walk_app _ _ _ (f1,3) _ lo (lo+2*S len) hi _ _ 1 _ _ _ eq_refl _ _).
   + apply R0;[lia|lia].
   + replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply W1;[replace (S j+S len) with (j+S (S len)) by lia;exact Lo|lia].
Qed.
Lemma linkedW k sts len : forall j,(forall i,j<=i<j+len -> xCarry (sts i)=true -> S i<j+len /\ CarryOK k i sts) -> lin3xz1_pass.linked k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j H;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [lin3xz1_pass.linked]. split;[|apply IH;intros i I E;destruct (H i ltac:(lia) E) as (A & B);split;[lia|exact B]].
 intro C. destruct (H j ltac:(lia) C) as (A & (B & _)). destruct len as [|len];[lia|]. rewrite lin3xz1_grow.rowsX_S. exact B.
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Definition CleanT (sts:nat->xstate) : Prop := (forall i,i<3+z -> GoodT k i (sts i)) /\ (forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) /\ (forall j,j<3+z -> xCarry (sts j)=true -> CarryOK k j sts) /\
 rU k 0<>rM k 0 /\ topDates k.
Lemma low_carry i : topDates k -> rU k i mod 4=0 -> i<3+z -> S i<=z.
Proof.
 intros (D0 & D1 & D2 & _) M I.
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 destruct (Nat.eq_dec i z) as [->|];[lia|]. destruct (Nat.eq_dec i (S z)) as [->|];[lia|]. destruct (Nat.eq_dec i (S (S z))) as [->|];[lia|]. lia.
Qed.
Lemma carry_zero sts j : GoodT k j (sts j) -> xCarry (sts j)=true -> rU k j mod 4=0.
Proof. intros (_ & G) E. destruct (sts j) as [s|c Bd nx];[discriminate E|]. exact (proj2 (proj2 G) E). Qed.
(* THE GAP, AN ARGUMENT *)
Variable Gap : nat->nat->Prop.
Hypothesis Row : forall j,j+5<=k -> (forall i,j=S i -> 13<=rU k i) -> (exists st,GoodT k j st) \/ Gap k j.
Definition GapAt : Prop := exists j,j+5<=k /\ Gap k j.
Theorem all_statesW len : len+4<=k -> (exists sts,forall i,i<len -> GoodT k i (sts i)) \/ GapAt.
Proof.
 induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (Row len J H) as [(st & F)|A];[|right;exists len;exact (conj J A)].
 left. exists (fun i=>if i=?len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
Theorem clean_orW : (exists sts,CleanT sts) \/ GapAt.
Proof.
 pose proof (m7 n0 z Kz) as K. assert (K9:9<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia). pose proof (lin3xw9_top.top_dates k K9) as D.
 destruct (all_statesW (3+z) ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 assert (T:rU k 0<>rM k 0) by (pose proof (lin3xy1_near.two_far k ltac:(lia));lia).
 assert (N:forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) by (intros i E I;exact (low_carry i D (carry_zero sts i (G i I) E) I)).
 left. exists sts. split;[exact G|]. split;[exact N|]. split;[|exact (conj T D)].
 intros j J E. pose proof (N j E J) as Lo. exact (up_any k j sts K9 ltac:(lia) (G j J) E (G (S j) ltac:(lia))).
Qed.
Section States.
Variable sts : nat->xstate.
Hypothesis Cl : CleanT sts.
Local Notation rows := (rowsX k sts 0 (3+z)).
Local Notation ups := (rowsX k sts 2 (S z)).
Theorem pass_upsX : lin3xv4_entry.PassL n0 z (xrowsB k 1 false (rowsX k sts 1 (2+z))).
Proof.
 pose proof Cl as (G & N & A & _). intros R c Start.
 assert (Lk:lin3xz1_pass.linked k 1 (rowsX k sts 1 (2+z))) by (apply linkedW;intros i I E;pose proof (N i E ltac:(lia));split;[lia|exact (A i ltac:(lia) E)]).
 exact (lin3xz1_pass.pass_all n z (rowsX k sts 1 (2+z)) R c Kz (lin3xz1_grow.rowsX_len k sts 1 (2+z)) Lk (factsX k sts (2+z) 1 (fun i I=>G i ltac:(lia))) Start).
Qed.
Lemma headX b X : xrowsB k 0 b rows X=xrowB k 0 b (sts 0) (xrowsB k 1 (xCarry (sts 0)) (rowsX k sts 1 (2+z)) X).
Proof. change (3+z) with (S (2+z)). rewrite lin3xz1_grow.rowsX_S. reflexivity. Qed.
Theorem entry_any c Bd nx us : AnyF k 0 c Bd nx -> (c=true -> match us with (_,s)::_ => lin3xz1_pass.Raises k 1 s | nil => False end) -> lin3xv4_entry.PassL n0 z (xrowsB k 1 false us) ->
 EntryBL n0 z (fun X=>Bd false (xrowsB k 1 c us X)).
Proof.
 intros Lf Ab Ps src Start Nx. pose proof (m7 n0 z Kz) as K. destruct (two_mapL n0 z Kz Z1 _ src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (two_site n0 c Bd nx _ _ mid K Lf (lin3xz1_pass.next_walk k 0 c us X Ab) Bt) as (root & R2 & At).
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
   intro E. change (2+z) with (S (S z)). rewrite lin3xz1_grow.rowsX_S. exact (proj1 (A0 E)).
Qed.
(* THE LAST FRONT *)
Lemma last_f1X b f : tlast b f rows=F1.
Proof.
 destruct Cl as (G & N & A & T & (D0 & D1 & D2 & D3 & D4)). pose proof (m7 n0 z Kz) as K. replace (3+z) with (z+3) by lia. rewrite rowsX_app. destruct (tlast_app (rowsX k sts 0 z) (rowsX k sts (0+z) 3) b f) as (b1 & g & ->). rewrite Nat.add_0_l.
 change 3 with (S (S (S 0))). rewrite !lin3xz1_grow.rowsX_S. unfold lin3xz1_grow.rowsX. cbn [tlast List.seq List.map].
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 assert (Oz:sts z=Old (kindE k z)).
 { pose proof (G z ltac:(lia)) as Q. destruct (sts z) as [s|c Bd g0];destruct Q as (_ & Q & Q2);[subst s;reflexivity|exfalso]. pose proof (proj1 Q) as Q1. destruct Q2 as (Q2 & _). destruct D3 as [E3|E3];[lia|]. destruct E3 as (_ & E3). lia. }
 assert (Ox:sts (S (S z))=Old (kindE k (S (S z)))).
 { pose proof (G (S (S z)) ltac:(lia)) as Q. destruct (sts (S (S z))) as [s|c Bd g0];destruct Q as (_ & Q & _);[subst s;reflexivity|exfalso]. pose proof (proj1 Q). lia. }
 pose proof (proj1 (G z ltac:(lia))) as Ua. pose proof (proj1 (G (S z) ltac:(lia))) as Ub. pose proof (proj1 (G (S (S z)) ltac:(lia))) as Uc.
 assert (Cz:xCarry (sts (S z))=false) by (destruct (xCarry (sts (S z))) eqn:E;[exfalso;pose proof (N (S z) E ltac:(lia));lia|reflexivity]).
 rewrite Cz,Oz,Ox,(tnext_plain _ _ (Old (kindE k (S (S z))))). cbn [xnext].
 assert (S0:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k z))=1) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k z) 4);pose proof (Z.div_mod (Z.of_nat (rU k z)-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k z)-9) 4 ltac:(lia));lia).
 assert (S1:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S z)))=2) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));lia).
 assert (S2:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S (S z))))=0) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S (S z))) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));lia).
 assert (M3:(Z.of_nat (rU k (S z)) mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,D1;reflexivity).
 assert (Fa:tnext b1 g (Z.of_nat (rU k z)) (Old (kindE k z))<>F1).
 { destruct D3 as [E3|E3];[rewrite (tie_reg k z E3)|rewrite (paid_reg k z K ltac:(lia) E3)];cbn [tnext xnext enextS nextS];unfold lin3ze1_read.tieNx;rewrite S0;[destruct b1,g|];discriminate. }
 assert (Fb1:forall b0 h,h<>F1 -> tnext b0 h (Z.of_nat (rU k (S z))) (sts (S z))=F1).
 { intros b0 h H. pose proof (G (S z) ltac:(lia)) as Q. pose proof (factY k (S z) _ Q) as Fb. destruct (sts (S z)) as [s|c Bd g0];[|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fb)))))) D1 b0 h H)].
   destruct Fb as (Fb & _). destruct s as [s|];[|cbn [tnext xnext enextS];unfold leanNext;rewrite M3;reflexivity]. pose proof (Nat.div_mod_eq (rU k (S z)) 4) as Dv. destruct s;cbn [tnext xnext enextS nextS];unfold lin3ze1_read.tieNx;rewrite ?S1;try reflexivity.
   - destruct b0,h;try reflexivity. exfalso. exact (H eq_refl).
   - unfold lin3xe2_num.oddFront. rewrite M3. reflexivity.
   - cbn [eFact] in Fb. destruct Fb as (_ & M4 & _). lia. }
 rewrite (Fb1 _ _ Fa),(tie_reg k (S (S z)) D4). cbn [enextS nextS]. rewrite S2. reflexivity.
Qed.

(* THE ROWS, row two's walk given *)
Theorem clean_rowsX b f : RX k 0 b (sts 0) f -> RowsL n0 z f (xrowsB k 0 b rows).
Proof.
 intros Rw. pose proof Cl as (G & N & A & _). pose proof (m7 n0 z Kz) as K.
 assert (Fs:xFacts k 0 rows) by (apply factsX;intros i I;apply G;lia).
 pose proof (rowsW_walk k sts K (3+z) 0 b f ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i _ I E=>A i ltac:(lia) E) (fun _=>Rw)) as W.
 rewrite (last_f1X b f) in W. exists (xrowsG k 0 b rows),3. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (xgrow n0 rows K 0 b Fs) as Gr. rewrite lin3xz1_grow.rowsX_len in Gr. pose proof (lin3xz1_grow.grow_all n0 z sts b Kz Z1 (c24 n0 z Kz) N) as Sm. lia.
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
Theorem rows_cover : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ GapAt.
Proof.
 destruct clean_orW as [(sts & Cl)|G];[left|right;exact G]. exists (xrowsB k 0 false (rowsX k sts 0 (3+z))). split;[exact (clean_entryX sts Cl)|]. intro f. apply (clean_rowsX sts Cl false f).
 apply rx_plain;[exact (m7 n0 z Kz)|pose proof (m7 n0 z Kz);lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: row two's deadline raised by one *)
Theorem rows_cover_again : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ GapAt.
Proof.
 intros M X. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_orW as [(sts & Cl)|G];[left|right;exact G].
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs.
 exists (xrowsB k 0 false (rowsX k sts 0 (3+z))),(xrowsB k 0 true (rowsX k sts 0 (3+z))).
 split;[exact (with_again n0 z _ _ (clean_entryX sts Cl) (againX sts Cl M))|exact (clean_rowsX sts Cl true FE (raiseX sts Cl Rs))].
Qed.
End Cover.
