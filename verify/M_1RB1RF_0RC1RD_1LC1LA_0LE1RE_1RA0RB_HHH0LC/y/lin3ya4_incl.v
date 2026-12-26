(* lin3ya4_incl, by hand (stage lin3ya4): THE OLD CHILD FORMS ARE CONTAINED IN kidG, for ALL tables, no side condition.
   rows_in : the old row tests (paid, tight, low, odd third; index form) give row two's test and tailK on the same table read as a product (lin3xs4_over.prodOf);  the old childT (a floor for cut rows) is not needed: the paid test asks more.
   prodM_in : lin3xu1's kidProdM at any width;  two_in : lin3xt3's kidTwoT at any width (its table does not name row two's kind: evenOf does).
   old_prodM, old_prodT, old_first, old_two : the OLD checkers (1024 bits) themselves. No level, no step bound. *)
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3ya3_z_xe2_num lin3xs4_reg.
From L3 Require lin3xu9_wkid lin3xu9_test lin3ya8_z_xu9_test lin3xs8_kreg lin3xs8_test lin3ya3_z_xs8_test lin3xf5_kid lin3ya0_z_xf5_kid lin3x92_level lin3ya0_z_x92_level lin3xu4_wkid lin3xt4_mreg lin3y03_gap lin3ya0_z_y03_gap lin3ya0_old lin3ya0_eq0 lin3ya0_eq1 lin3ya3_swap lin3xu1_kid lin3xt3_kid lin3xt3_floorodd lin3ya3_z_xt3_floorodd lin3xs4_kid lin3ya8_z_xs4_kid lin3ya0_width lin3xe2_reg lin3w48_c_w12_level lin3w12_rowg lin3f27_link lin3xs4_over lin3ex4_kid lin3xs9_reg lin3ya0_z_xe2_num lin3ya8_z_xu1_kid lin3ya8_z_xt3_kid lin3ya4_rows lin3ya4_prod lin3ya4_stops.
Import lin3ya4_rows lin3ya4_prod.
Local Open Scope nat_scope.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation markZ := lin3w48_c_w12_level.markZ.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Definition norm (l:list Z) : list (Z*rkind) := List.map (fun U=>(U,Norm)) l.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
(* 1. the list form *)
Lemma skip_cons (us:list Z) i : i<length us -> List.skipn i us=List.nth i us 0%Z::List.skipn (S i) us.
Proof. revert i. induction us as [|U us IH];intros i H;[cbn in H;lia|]. destruct i as [|i];[reflexivity|]. cbn [List.skipn List.nth]. exact (IH i ltac:(cbn in H;lia)). Qed.
Lemma fill_ties n : forall M l,lin3xe2_reg.fill n M (norm l)=norm (List.firstn n (l++tiesFrom (n-length l) (match l with nil => 4*M+9 | _ => List.last l 0 end)%Z)).
Proof.
 induction n as [|n IH];intros M l;[reflexivity|]. destruct l as [|U l].
 - cbn [norm List.map lin3xe2_reg.fill app length Nat.sub tiesFrom List.firstn]. replace ((4*M+9-9)/4)%Z with M by (replace (4*M+9-9)%Z with (M*4)%Z by ring;symmetry;exact (Z.div_mul M 4 ltac:(discriminate))).
   f_equal. rewrite (IH _ nil). cbn [app length]. rewrite Nat.sub_0_r. do 2 f_equal. destruct n as [|n];[reflexivity|]. cbn [tiesFrom]. replace ((4*((M-9)/4)+9-9)/4)%Z with ((M-9)/4)%Z by (replace (4*((M-9)/4)+9-9)%Z with ((M-9)/4*4)%Z by ring;symmetry;exact (Z.div_mul _ 4 ltac:(discriminate))). reflexivity.
 - cbn [norm List.map lin3xe2_reg.fill app length Nat.sub List.firstn]. f_equal. rewrite (IH _ l). do 2 f_equal. f_equal. destruct l as [|V l];[|reflexivity].
   cbn [length List.last]. rewrite Nat.sub_0_r. destruct n as [|n];[reflexivity|]. cbn [tiesFrom]. replace ((4*((U-9)/4)+9-9)/4)%Z with ((U-9)/4)%Z by (replace (4*((U-9)/4)+9-9)%Z with ((U-9)/4*4)%Z by ring;symmetry;exact (Z.div_mul _ 4 ltac:(discriminate))). reflexivity.
Qed.
Lemma up_in k X tb U4 us : forall n i,i+n<=length us -> (forall j,i<=j<i+n -> lin3ya0_z_w48_fast.aboveE k X tb U4 us j=true) ->
 upK k X (getE k X tb) (S i) (markZ U4 us i) (norm (List.firstn n (List.skipn i us)))=true.
Proof.
 induction n as [|n IH];intros i L H;[reflexivity|]. rewrite (skip_cons us i ltac:(lia)). cbn [List.firstn norm List.map upK]. pose proof (H i ltac:(lia)) as A. unfold lin3ya0_z_w48_fast.aboveE in A. cbv zeta in A.
 assert (E:rowT k X (S i) (List.nth i us 0%Z) (markZ U4 us i) Norm (getE k X tb (S (S (S i))))=true).
 { cbn [rowT]. apply both in A. destruct A as (A & B). rewrite A. destruct (List.nth i us 0%Z<?markZ U4 us i)%Z;exact B. }
 unfold kidT. rewrite E. exact (IH (S i) ltac:(lia) (fun j Hj=>H j ltac:(lia))).
Qed.
Lemma fronts_in U4 us : forall n i,i+n<=length us -> lin3xe2_reg.endT (fronts U4 us i) (upF (fronts U4 us i) (markZ U4 us i) (norm (List.firstn n (List.skipn i us))))=match fronts U4 us (i+n) with lin3f27_link.F1 => true | _ => false end.
Proof.
 induction n as [|n IH];intros i L;[rewrite Nat.add_0_r;destruct (fronts U4 us i);reflexivity|]. rewrite (skip_cons us i ltac:(lia)). cbn [List.firstn norm List.map upF]. cbv zeta. cbn [lin3xe2_reg.endT].
 replace (i+S n) with (S i+n) by lia. rewrite <-(IH (S i) ltac:(lia)). reflexivity.
Qed.
Lemma all_in f l : allE f l=true -> forall i,List.In i l -> f i=true.
Proof. induction l as [|a l IH];intros H i I;[destruct I|]. cbn [allE] in H. apply both in H. destruct H as (A & B). destruct I as [->|I];[exact A|exact (IH B i I)]. Qed.
(* rows four and up *)
Lemma high_in k z X U3 U4 us l f : length us>=z -> lin3xe2_reg.fill (S z) ((U3-9)/4)%Z l=norm (List.firstn (S z) (U4::us)) ->
 bigT k U4=true -> cutE (getE k X (table k X (3+z)) 2) U4 ((U3-9)/4)%Z X=true -> lin3ya0_z_w48_fast.upF k X (table k X (3+z)) z U4 us=true -> frontT U4 us z=true ->
 let vs:=lin3xe2_reg.fill (S z) ((U3-9)/4)%Z l in lin3xe2_reg.endT f (upF f ((U3-9)/4) vs)=true /\ upK k X (getE k X (table k X (3+z))) 0 ((U3-9)/4) vs=true.
Proof.
 intros L Ev B4 C4 Up Fr vs. unfold vs. rewrite Ev. cbn [List.firstn norm List.map upF upK]. cbv zeta. unfold lin3ya0_z_w48_fast.upF in Up. apply both in Up. destruct Up as (_ & Up).
 assert (E:nextF f U4 ((U3-9)/4) Norm=fronts U4 us 0) by (rewrite get_eq in C4;exact (cut_front_any _ _ _ _ _ _ C4)).
 split.
 - rewrite E. cbn [lin3xe2_reg.endT]. pose proof (fronts_in U4 us z 0 L) as H. cbn [List.skipn] in H. change (markZ U4 us 0) with ((U4-9)/4)%Z in H. unfold norm in H. rewrite H. exact Fr.
 - assert (R:rowT k X 0 U4 ((U3-9)/4) Norm (getE k X (table k X (3+z)) 2)=true).
   { cbn [rowT]. pose proof C4 as C. unfold cutE in C. assert (N:(9<=?U4)%Z=true /\ (U4<?(U3-9)/4)%Z=true) by (rewrite get_eq,cut_e in C4;unfold lin3ya0_z_w48_c_w12_level.cutT in C4;repeat rewrite Bool.andb_true_iff in C4;tauto). destruct N as (N & J). rewrite N,J,B4. exact C4. }
   unfold kidT. rewrite R. pose proof (up_in k X (table k X (3+z)) U4 us z 0 L) as H. cbn [List.skipn] in H. apply H. intros j Hj. apply (all_in _ _ Up). apply List.in_seq. lia.
Qed.
(* 2. a table of the old route *)
Lemma above_len z r : length (above z r)>=z.
Proof. unfold above. cbv zeta. rewrite List.app_length. assert (T:forall n U,length (tiesFrom n U)=n) by (induction n as [|n IH];intro U;[reflexivity|cbn;rewrite IH;reflexivity]). rewrite T. lia. Qed.
Lemma fill_above z (r:RegLevel) U2 U3 U4 us : gCut r=U2::U3::U4::us -> lin3xe2_reg.fill (S z) ((U3-9)/4)%Z (norm (U4::us))=norm (List.firstn (S z) (U4::above z r)).
Proof.
 intro E. rewrite fill_ties. unfold above. rewrite E. cbn [List.skipn length Nat.sub app]. cbv zeta. do 4 f_equal.
Qed.
Lemma third_norm k X U M e : bigT k U=true -> cutE e U M X=true -> thirdK k X U M Norm e=true.
Proof. intros A B. unfold thirdK. rewrite A,B. reflexivity. Qed.
Theorem rest_in k z (r:RegLevel) U2 U3 U4 us : gCut r=U2::U3::U4::us -> frontT U4 (above z r) z=true -> restF k z (scaleT k) U2 U3 U4 (above z r)=true -> tailK k z (scaleT k) U2 ((U3,Norm)::norm (U4::us))=true.
Proof.
 intros E Fr T. unfold restF in T. cbv zeta in T. do 5 (apply both in T;let A:=fresh "A" in destruct T as (T & A)).
 unfold tailK. cbv zeta. rewrite T,(third_norm _ _ _ _ _ A3 A2).
 destruct (high_in k z (scaleT k) U3 U4 (above z r) (norm (U4::us)) (nextF lin3f27_link.F1 U3 ((U2-9)/4) Norm) (above_len z r) (fill_above z r U2 U3 U4 us E) A1 A0 A Fr) as (H1 & H2). rewrite H1. exact H2.
Qed.
Theorem restU_in k z (r:RegLevel) U2 U3 U4 us : gCut r=U2::U3::U4::us -> frontT U4 (above z r) z=true -> restUF k z (scaleT k) U2 U3 U4 (above z r)=true -> tailK k z (scaleT k) U2 ((U3,OddU)::norm (U4::us))=true.
Proof.
 intros E Fr T. unfold restUF in T. cbv zeta in T. do 4 (apply both in T;let A:=fresh "A" in destruct T as (T & A)).
 unfold tailK. cbv zeta. rewrite T. cbn [thirdK]. unfold oddK at 1. rewrite A2.
 destruct (high_in k z (scaleT k) U3 U4 (above z r) (norm (U4::us)) (nextF lin3f27_link.F1 U3 ((U2-9)/4) OddU) (above_len z r) (fill_above z r U2 U3 U4 us E) A1 A0 A Fr) as (H1 & H2). rewrite H1. exact H2.
Qed.
Lemma cut3 (l:list Z) : Nat.leb 3 (length l)=true -> exists a b c us,l=a::b::c::us.
Proof. destruct l as [|a [|b [|c us]]];intro H;try discriminate H. exists a,b,c,us. reflexivity. Qed.
Theorem rows_in k z r : Nat.leb 3 (length (gCut r))=true -> rowsT k z r=true ->
 (match gW r with Paid|Odd3|Low2 => (row 0 r+4<=?callZ r)%Z=true | Tight => True | _ => False end) ->
 twoK k (scaleT k) (callZ r) (row 0 r) (lin3xs4_over.secK r)=true /\ tailK k z (scaleT k) (row 0 r) (pRows (lin3xs4_over.prodOf r))=true.
Proof.
 intros L Rw Dn. destruct (cut3 _ L) as (U2 & U3 & U4 & us & E). unfold rowsT in Rw. cbv zeta in Rw. unfold lin3xs4_over.prodOf,lin3xs4_over.secK. unfold row in *. rewrite E in *. cbn [List.nth List.tl pRows] in *.
 apply both in Rw. destruct Rw as (Fr & Rw). fold (norm (U4::us)). destruct (gW r);cbn [lin3xs4_over.thirdK];try contradiction.
 - unfold levelF in Rw. cbv zeta in Rw. rewrite get_eq in Rw at 1. do 6 (apply both in Rw;let A:=fresh "A" in destruct Rw as (Rw & A)). split;[unfold twoK;rewrite Dn,Rw;exact A4|].
   apply (rest_in k z r U2 U3 U4 us E Fr). unfold restF. cbv zeta. unfold bigT in Rw. replace (9<=?U2)%Z with true by (symmetry;apply Z.leb_le;apply Z.leb_le in Rw;lia). rewrite A3,A2,A1,A0. exact A.
 - apply both in Rw. destruct Rw as (Rw & R). apply both in Rw. destruct Rw as (_ & P). exact (conj P (rest_in k z r U2 U3 U4 us E Fr R)).
 - apply both in Rw. destruct Rw as (P & R). split;[|exact (rest_in k z r U2 U3 U4 us E Fr R)].
   pose proof P as Q. unfold lowF in Q. cbv zeta in Q. do 8 (apply both in Q;destruct Q as (Q & _)). apply Z.eqb_eq in Q. rewrite Q. cbn [Z.eqb twoK]. rewrite P. reflexivity.
 - apply both in Rw. destruct Rw as (P & R). split;[|exact (restU_in k z r U2 U3 U4 us E Fr R)].
   unfold twoK. rewrite Dn,P. replace (bigT k U2) with true;[reflexivity|symmetry].
   unfold restUF in R. cbv zeta in R. do 3 (apply both in R;destruct R as (R & _)). apply both in R. destruct R as (R & O). unfold oddRowE in O. cbv zeta in O. do 6 (apply both in O;destruct O as (O & _)). apply both in O. destruct O as (O & B). apply both in O. destruct O as (_ & J).
   apply Z.leb_le in B,J. unfold bigT. apply Z.leb_le. pose proof (Z.mul_div_le (U2-9) 4 ltac:(lia)). lia.
Qed.
(* 3. the child checkers, at any width *)
Local Notation kidStopM := lin3ya8_z_xu1_kid.kidStopM.
Lemma size_num k z r : sizeT k z r=true -> k=z+7 /\ 1<=z /\ Nat.leb 3 (length (gCut r))=true.
Proof. intro H. unfold sizeT in H. do 7 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Nat.leb_le in A5. exact (conj H (conj A5 A0)). Qed.
Definition rootOld (k:nat) (r:RegLevel) : bool := if lin3xu1_kid.firstPart r then true else (row 0 r+4<=?callZ r)%Z &&& (if lin3ya8_z_xs4_kid.kidFree k r then true else if lin3ya8_z_xu1_kid.occ3Part k r then true else lin3ya8_z_xs4_kid.kidOcc k r).
Lemma root_in k r : rootOld k r=true ->
 rootK k (gR r) (gC r) (lin3xs4_over.secK r)=true /\ (match gW r with Paid|Odd3|Low2 => (row 0 r+4<=?callZ r)%Z=true | Tight => True | _ => False end).
Proof.
 intro A. unfold rootOld in A. unfold rootK,lin3xs4_over.secK. cbv zeta. destruct (lin3xu1_kid.firstPart r) eqn:Fp.
 - unfold lin3xu1_kid.firstPart in Fp. apply both in Fp. destruct Fp as (Fp & Lg). apply both in Fp. destruct Fp as (Fi & Rg). unfold lin3xs9_reg.rowG in Rg. unfold lin3xs9_reg.lowG in Lg.
   destruct (gR r);try discriminate Fi;(split;[reflexivity|]);destruct (gW r);try discriminate Rg;first [exact Rg|exact Lg|exact Logic.I].
 - apply both in A. destruct A as (Dn & A). destruct (lin3ya8_z_xs4_kid.kidFree k r) eqn:Fr;[|destruct (lin3ya8_z_xu1_kid.occ3Part k r) eqn:O3].
   + unfold lin3ya8_z_xs4_kid.kidFree in Fr. apply both in Fr. destruct Fr as (Fr & _). unfold lin3ex4_kid.rootX in Fr.
     destruct (gR r);try discriminate Fr;destruct (gW r);try discriminate Fr;cbn [lin3ex4_kid.paidRow andb orb] in Fr;(split;[|exact Dn]);first [reflexivity|destruct (gC r mod 4=?0)%Z;[reflexivity|exact Fr]|destruct (gC r mod 4=?1)%Z;[reflexivity|exact Fr]].
   + unfold lin3ya8_z_xu1_kid.occ3Part in O3. do 2 (apply both in O3;let B:=fresh "B" in destruct O3 as (O3 & B)). apply both in O3. destruct O3 as (M & R3). destruct (gW r);try discriminate B0. rewrite M. destruct (gR r);try discriminate R3;(split;[|exact Dn]);try reflexivity;destruct (gC r mod 4=?1)%Z;reflexivity.
   + unfold lin3ya8_z_xs4_kid.kidOcc in A. do 2 (apply both in A;destruct A as (A & _)). apply both in A. destruct A as (Oc & Pw). unfold lin3xs4_kid.occRootK in Oc.
     destruct (gR r);try discriminate Oc;destruct (gW r);try discriminate Pw;(split;[|exact Dn]);cbn [isPaid];try (rewrite Oc;reflexivity);destruct (gC r mod 4=?1)%Z;try reflexivity;cbn [orb] in Oc;try (rewrite Oc;reflexivity);discriminate Oc.
Qed.
(* ANY stop test that holds, over the old frame *)
Theorem frame_in st n0 z r : let k:=level (S n0) in Nat.eqb (k mod 4) 0=true -> sizeT k z r=true -> stopR st n0 (gR r) (gS r) (gC r) (gQ r)=true -> rootT k (gR r) (gC r)=true -> rowsT k z r=true -> rootOld k r=true ->
 kidG st n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intros k K4 Sz St Ro Rw Ol. destruct (root_in k r Ol) as (Rk & Dn). destruct (size_num k z r Sz) as (Kz & Z1 & L). destruct (rows_in k z r L Rw Dn) as (T2 & Tl).
 unfold kidG,partsK. cbv zeta. fold k. cbn [pS pR pQ pC pTwo fst snd lin3xs4_over.prodOf].
 rewrite (proj2 (Nat.eqb_eq _ _) Kz),(proj2 (Nat.leb_le _ _) Z1),K4,St,Ro,Rk. unfold callZ in T2. rewrite T2. exact Tl.
Qed.
Theorem prodM_in n0 z r : lin3ya8_z_xu1_kid.kidProdM n0 z r=true -> kidG lin3ya4_stops.oldS n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intro H. unfold lin3ya8_z_xu1_kid.kidProdM,lin3ya8_z_xu1_kid.partsK in H. cbv zeta in H. set (k:=level (S n0)) in *.
 do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). do 2 (apply both in A1;let B:=fresh "B" in destruct A1 as (A1 & B)).
 refine (frame_in _ n0 z r H A1 _ B0 B A). unfold stopR,lin3ya4_stops.oldS. fold k. rewrite A2. reflexivity.
Qed.
(* lin3xt3's branch: row two unpaid; the kind is read from the date *)
Definition twoOf (r:RegLevel) : ProdLevel := Build_ProdLevel (gS r) (gR r) (gQ r) (gC r) (row 0 r,if (row 0 r mod 4=?2)%Z then SEven else SOdd) (norm (List.tl (gCut r))).
Theorem two_in n0 z r : lin3ya8_z_xt3_kid.kidTwoT n0 z r=true -> kidG lin3ya4_stops.oldS n0 z (twoOf r)=true.
Proof.
 intro H. unfold lin3ya8_z_xt3_kid.kidTwoT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 do 9 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). destruct (size_num k z r A6) as (Kz & Z1 & L). destruct (cut3 _ L) as (U2 & U3 & U4 & us & E).
 unfold lin3ya8_z_xt3_kid.twoT in A2. apply both in A2. destruct A2 as (T2 & R).
 assert (Tl:tailK k z (scaleT k) (row 0 r) (norm (List.tl (gCut r)))=true) by (unfold row in *;rewrite E in *;exact (rest_in k z r U2 U3 U4 us E A3 R)).
 assert (Tw:twoK k (scaleT k) (callZ r) (row 0 r) (if (row 0 r mod 4=?2)%Z then SEven else SOdd)=true).
 { destruct (row 0 r mod 4=?2)%Z;cbn [twoK];[rewrite T2;destruct (lowF k (scaleT k) (callZ r) (row 0 r));reflexivity|exact T2]. }
 assert (Rk:rootK k (gR r) (gC r) (if (row 0 r mod 4=?2)%Z then SEven else SOdd)=true).
 { unfold rootK. cbv zeta. destruct (lin3ya8_z_xt3_kid.freeR k r) eqn:Fr.
   - unfold lin3ya8_z_xt3_kid.freeR in Fr. apply both in Fr. destruct Fr as (Fr & _). unfold lin3ex4_kid.rootX in Fr. destruct (gR r);try discriminate Fr;cbn [lin3ex4_kid.paidRow andb orb] in Fr;try reflexivity.
     + destruct (gC r mod 4=?1)%Z;[reflexivity|exact Fr].
     + destruct (gC r mod 4=?0)%Z;[reflexivity|exact Fr].
   - unfold lin3ya8_z_xt3_kid.occR in A. apply both in A. destruct A as (A & _). apply both in A. destruct A as (M & R3). rewrite M. destruct (gR r);try discriminate R3;reflexivity. }
 unfold kidG,partsK,stopR,lin3ya4_stops.oldS,lin3ya8_z_xu1_kid.kidStopM. cbv zeta. fold k. cbn [pS pR pQ pC pTwo pRows fst snd twoOf].
 rewrite (proj2 (Nat.eqb_eq _ _) Kz),(proj2 (Nat.leb_le _ _) Z1),H,A5,A0,A4,Rk. unfold callZ in Tw. rewrite Tw. exact Tl.
Qed.
End WidthS.
(* 4. THE OLD CHECKERS THEMSELVES, at 1024 bits *)
Section Old.
Local Existing Instance lin3ya0_width.w1024.
Lemma same_prodM n0 z r : lin3ya0_old.below n0 z -> lin3ya8_z_xu1_kid.kidProdM n0 z r=lin3xu1_kid.kidProdM n0 z r.
Proof.
 intros (A & B). unfold lin3ya8_z_xu1_kid.kidProdM,lin3xu1_kid.kidProdM,lin3ya8_z_xu1_kid.partsK,lin3xu1_kid.partsK. cbv zeta. rewrite lin3ya0_eq1.s_y03_level_sizeT,lin3ya0_eq1.s_y03_level_rowsT by assumption.
 cbv beta delta [lin3ya8_z_xu1_kid.kidStopM lin3xu1_kid.kidStopM lin3ya8_z_xs4_kid.kidStopT lin3xs4_kid.kidStopT lin3ya8_z_xs4_kid.kidFree lin3xs4_kid.kidFree lin3ya8_z_xs4_kid.kidOcc lin3xs4_kid.kidOcc lin3ya8_z_xu1_kid.occ3Part lin3xu1_kid.occ3Part]. lin3ya3_swap.sw0. reflexivity.
Qed.
Lemma cap_prodM n0 z r : lin3xu1_kid.kidProdM n0 z r=true -> lin3ya0_old.below n0 z.
Proof. intro H. unfold lin3xu1_kid.kidProdM,lin3xu1_kid.partsK in H. cbv zeta in H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). do 2 (apply both in H;destruct H as (H & _)). exact (lin3ya0_old.size3 n0 z r H). Qed.
Theorem old_prodM n0 z r : lin3xu1_kid.kidProdM n0 z r=true -> kidG lin3ya4_stops.oldS n0 z (lin3xs4_over.prodOf r)=true.
Proof. intro H. apply prodM_in. rewrite (same_prodM n0 z r (cap_prodM n0 z r H)). exact H. Qed.
Theorem old_prodT n0 z r : lin3xs4_kid.kidProdT n0 z r=true -> kidG lin3ya4_stops.oldS n0 z (lin3xs4_over.prodOf r)=true.
Proof. intro H. exact (old_prodM n0 z r (lin3xu1_kid.keep_kid n0 z r H)). Qed.
Theorem old_first n0 z r : lin3xs9_reg.firstT n0 z r=true -> kidG lin3ya4_stops.oldS n0 z (lin3xs4_over.prodOf r)=true.
Proof. intro H. exact (old_prodM n0 z r (lin3xu1_kid.keep_first n0 z r H)). Qed.
Lemma same_two n0 z r : lin3ya0_old.below n0 z -> lin3ya8_z_xt3_kid.kidTwoT n0 z r=lin3xt3_kid.kidTwoT n0 z r.
Proof.
 intros (A & B). unfold lin3ya8_z_xt3_kid.kidTwoT,lin3xt3_kid.kidTwoT,lin3ya8_z_xt3_kid.twoT,lin3xt3_kid.twoT. cbv zeta. rewrite lin3ya0_eq1.s_y03_level_sizeT,lin3ya0_eq1.s_w48_fast_restF by assumption.
 cbv beta delta [lin3ya8_z_xs4_kid.kidStopT lin3xs4_kid.kidStopT lin3ya8_z_xt3_kid.freeR lin3xt3_kid.freeR lin3ya8_z_xt3_kid.occR lin3xt3_kid.occR lin3ya8_z_xt3_kid.low3F lin3xt3_kid.low3F lin3ya3_z_xt3_floorodd.odd20F lin3xt3_floorodd.odd20F lin3ya3_z_xt3_floorodd.over20E lin3xt3_floorodd.over20E]. lin3ya3_swap.sw0. reflexivity.
Qed.
Lemma cap_two n0 z r : lin3xt3_kid.kidTwoT n0 z r=true -> lin3ya0_old.below n0 z.
Proof. intro H. unfold lin3xt3_kid.kidTwoT in H. cbv zeta in H. do 7 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). exact (lin3ya0_old.size3 n0 z r H). Qed.
Theorem old_two n0 z r : lin3xt3_kid.kidTwoT n0 z r=true -> kidG lin3ya4_stops.oldS n0 z (twoOf r)=true.
Proof. intro H. apply two_in. rewrite (same_two n0 z r (cap_two n0 z r H)). exact H. Qed.
(* the newer child branches: one frame, four stop tests *)
Lemma old_frame st n0 z r : let k:=level (S n0) in Nat.eqb (k mod 4) 0=true -> lin3y03_level.sizeT k z r=true -> lin3y03_num.rootT k (gR r) (gC r)=true -> lin3y03_level.rowsT k z r=true ->
 (row 0 r+4<=?callZ r)%Z=true -> (if lin3xs4_kid.kidFree k r then true else lin3xs4_kid.kidOcc k r)=true -> stopR st n0 (gR r) (gS r) (gC r) (gQ r)=true -> kidG st n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intros k K4 Sz Ro Rw Dn Rt St. pose proof (lin3ya0_old.size3 n0 z r Sz) as (A & B). apply (frame_in st n0 z r K4).
 - rewrite lin3ya0_eq1.s_y03_level_sizeT by assumption. exact Sz.
 - exact St.
 - lin3ya3_swap.sw0. exact Ro.
 - rewrite lin3ya0_eq1.s_y03_level_rowsT by assumption. exact Rw.
 - fold k. unfold rootOld. rewrite Dn. destruct (lin3xu1_kid.firstPart r);[reflexivity|]. assert (E1:lin3ya8_z_xs4_kid.kidFree k r=lin3xs4_kid.kidFree k r) by (unfold lin3ya8_z_xs4_kid.kidFree,lin3xs4_kid.kidFree;lin3ya3_swap.sw0;reflexivity).
   assert (E2:lin3ya8_z_xs4_kid.kidOcc k r=lin3xs4_kid.kidOcc k r) by (unfold lin3ya8_z_xs4_kid.kidOcc,lin3xs4_kid.kidOcc;lin3ya3_swap.sw0;reflexivity).
   rewrite E1,E2. destruct (lin3xs4_kid.kidFree k r);[reflexivity|]. destruct (lin3ya8_z_xu1_kid.occ3Part k r);[reflexivity|exact Rt].
Qed.
Theorem old_drop n0 z r : lin3xu9_wkid.dropKidT n0 z r=true -> kidG lin3ya4_stops.dropS n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intro H. unfold lin3xu9_wkid.dropKidT,lin3xu9_wkid.partsW in H. cbv zeta in H. do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). do 2 (apply both in A2;let B:=fresh "B" in destruct A2 as (A2 & B)).
 refine (old_frame _ n0 z r H A2 B0 B A3 A _). unfold stopR,lin3ya4_stops.dropS,lin3ya8_z_xu9_test.dropK. unfold lin3xu9_test.dropK in A0. lin3ya3_swap.sw0. rewrite A0. reflexivity.
Qed.
Theorem old_full n0 z r : lin3xs8_kreg.kidFullT n0 z r=true -> kidG lin3ya4_stops.fullS n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intro H. unfold lin3xs8_kreg.kidFullT,lin3xs8_kreg.commonN in H. cbv zeta in H. do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). do 3 (apply both in A1;let B:=fresh "B" in destruct A1 as (A1 & B)).
 refine (old_frame _ n0 z r H A1 B0 B A2 A _). apply both in B1. destruct B1 as (F & O). set (k:=level (S n0)) in *.
 assert (F':lin3ya3_z_xs8_test.fullT k (gQ r)=true) by (unfold lin3ya3_z_xs8_test.fullT;unfold lin3xs8_test.fullT in F;lin3ya3_swap.sw0;exact F).
 assert (O':lin3ya0_z_xf5_kid.overT k (gQ r)=true) by (lin3ya3_swap.sw0;exact O).
 unfold stopR,lin3ya4_stops.fullS. cbv zeta. fold k. rewrite F',O'. destruct (lin3ex4_kid.isFirst (gR r)) eqn:Fi;[|reflexivity]. destruct (lin3ya0_z_x92_level.tollT k (gQ r));[reflexivity|].
 assert (G:lin3y03_gap.gapT k (gC r)=true).
 { destruct (lin3xs4_kid.kidFree k r) eqn:Fr.
   - unfold lin3xs4_kid.kidFree in Fr. apply both in Fr. destruct Fr as (_ & Fr). rewrite Fi in Fr. exact Fr.
   - exfalso. unfold lin3xs4_kid.kidOcc in A. do 3 (apply both in A;destruct A as (A & _)). destruct (gR r);try discriminate Fi;discriminate A. }
 lin3ya3_swap.sw0. rewrite G. reflexivity.
Qed.
(* lin3xu4's windows and lin3xt4's lie inside dropS's (READ from the constants); as Coq statements the new test is a hypothesis, a comparison of two numbers *)
Theorem old_word n0 z r : lin3xu4_wkid.wordKidT n0 z r=true -> lin3ya4_stops.dropS n0 false (gS r) (gQ r)=true -> kidG lin3ya4_stops.dropS n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intros H D. unfold lin3xu4_wkid.wordKidT,lin3xu4_wkid.partsW in H. cbv zeta in H. do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). do 2 (apply both in A2;let B:=fresh "B" in destruct A2 as (A2 & B)).
 refine (old_frame _ n0 z r H A2 B0 B A3 A _). unfold stopR. change (lin3ya4_stops.dropS n0 (lin3ex4_kid.isFirst (gR r)) (gS r) (gQ r)) with (lin3ya4_stops.dropS n0 false (gS r) (gQ r)). rewrite D. reflexivity.
Qed.
Theorem old_merge n0 z r : lin3xt4_mreg.kidMergeR n0 z r=true -> lin3ya4_stops.dropS n0 false (gS r) (gQ r)=true -> kidG lin3ya4_stops.dropS n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intros H D. unfold lin3xt4_mreg.kidMergeR,lin3xt4_mreg.commonW in H. cbv zeta in H. do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). do 3 (apply both in A2;let B:=fresh "B" in destruct A2 as (A2 & B)).
 refine (old_frame _ n0 z r H A2 B0 B A3 _ _);[rewrite A0;reflexivity|]. unfold stopR. change (lin3ya4_stops.dropS n0 (lin3ex4_kid.isFirst (gR r)) (gS r) (gQ r)) with (lin3ya4_stops.dropS n0 false (gS r) (gQ r)). rewrite D. reflexivity.
Qed.
End Old.
