(* lin3ya1_rows (stage lin3ya1, by hand): THE OLD ROW TESTS READ AS THE PRODUCT'S, for all tables and widths (pinch and fold twin of the child's rest_in).
   rest_tail: the paid index form gives tailT;  paid_rows: row two Paid;  zero_rows: row two unpaid at 0 mod 4.  No level, no step bound. *)
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3ya3_z_xe2_num lin3xs4_reg lin3ya3_z_xs4_reg.
From L3 Require lin3ya0_width lin3xe2_reg lin3w48_c_w12_level lin3w12_rowg lin3f27_link lin3xs4_over lin3ya3_z_exv_num lin3ya3_z_xu1_four lin3ya0_z_w48_c_w12_level lin3ya1_wide.
Local Open Scope nat_scope.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation markZ := lin3w48_c_w12_level.markZ.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Definition norm (l:list Z) : list (Z*rkind) := List.map (fun U=>(U,Norm)) l.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
(* TWINS, to merge when stage lin3ya4 is closed: norm, skip_cons .. cut3 are those of lin3ya4_incl, cut_front_any that of lin3ya4_rows (that stage has no recheck yet, so its files are not imported) *)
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
Lemma fronts_in U4 us : forall n i,i+n<=length us -> lin3xe2_reg.endT (fronts U4 us i) (upF (fronts U4 us i) (markZ U4 us i) (norm (List.firstn n (List.skipn i us))))=match fronts U4 us (i+n) with lin3f27_link.F1 => true | _ => false end.
Proof.
 induction n as [|n IH];intros i L;[rewrite Nat.add_0_r;destruct (fronts U4 us i);reflexivity|]. rewrite (skip_cons us i ltac:(lia)). cbn [List.firstn norm List.map upF]. cbv zeta. cbn [lin3xe2_reg.endT].
 replace (i+S n) with (S i+n) by lia. rewrite <-(IH (S i) ltac:(lia)). reflexivity.
Qed.
Lemma all_in f l : allE f l=true -> forall i,List.In i l -> f i=true.
Proof. induction l as [|a l IH];intros H i I;[destruct I|]. cbn [allE] in H. apply both in H. destruct H as (A & B). destruct I as [->|I];[exact A|exact (IH B i I)]. Qed.
Lemma above_len z r : length (above z r)>=z.
Proof. unfold above. cbv zeta. rewrite List.app_length. assert (T:forall n U,length (tiesFrom n U)=n) by (induction n as [|n IH];intro U;[reflexivity|cbn;rewrite IH;reflexivity]). rewrite T. lia. Qed.
Lemma fill_above z (r:RegLevel) U2 U3 U4 us : gCut r=U2::U3::U4::us -> lin3xe2_reg.fill (S z) ((U3-9)/4)%Z (norm (U4::us))=norm (List.firstn (S z) (U4::above z r)).
Proof.
 intro E. rewrite fill_ties. unfold above. rewrite E. cbn [List.skipn length Nat.sub app]. cbv zeta. do 4 f_equal.
Qed.
Lemma cut3 (l:list Z) : Nat.leb 3 (length l)=true -> exists a b c us,l=a::b::c::us.
Proof. destruct l as [|a [|b [|c us]]];intro H;try discriminate H. exists a,b,c,us. reflexivity. Qed.
Lemma cut_front_any k j U M X f : cutE (direct k X j) U M X=true -> nextF f U M Norm=lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U).
Proof.
 intro T. rewrite lin3ya0_z_w48_fast.cut_e in T. unfold lin3ya0_z_w48_c_w12_level.cutT in T. repeat rewrite Bool.andb_true_iff in T.
 unfold nextF. replace (U<?M)%Z with true by (symmetry;tauto). reflexivity.
Qed.
Lemma up_tail k X tb U4 us : forall n i,i+n<=length us -> (forall j,i<=j<i+n -> lin3ya0_z_w48_fast.aboveE k X tb U4 us j=true) ->
 upT k X (getE k X tb) (S i) (markZ U4 us i) (norm (List.firstn n (List.skipn i us)))=true.
Proof.
 induction n as [|n IH];intros i L H;[reflexivity|]. rewrite (skip_cons us i ltac:(lia)). cbn [List.firstn norm List.map upT]. pose proof (H i ltac:(lia)) as A. unfold lin3ya0_z_w48_fast.aboveE in A. cbv zeta in A.
 assert (E:rowT k X (S i) (List.nth i us 0%Z) (markZ U4 us i) Norm (getE k X tb (S (S (S i))))=true).
 { cbn [rowT]. apply both in A. destruct A as (A & B). rewrite A. destruct (List.nth i us 0%Z<?markZ U4 us i)%Z;exact B. }
 rewrite E. exact (IH (S i) ltac:(lia) (fun j Hj=>H j ltac:(lia))).
Qed.
Theorem rest_tail k z (r:RegLevel) U2 U3 U4 us f2 : gCut r=U2::U3::U4::us -> frontT U4 (above z r) z=true -> restF k z (scaleT k) U2 U3 U4 (above z r)=true -> tailT k z (scaleT k) U2 f2 ((U3,Norm)::norm (U4::us))=true.
Proof.
 intros E Fr T. unfold restF in T. cbv zeta in T. do 5 (apply both in T;let A:=fresh "A" in destruct T as (T & A)). rename A into Up, A0 into C4, A1 into B4, A2 into C3, A3 into B3.
 unfold tailT. cbv zeta. rewrite T. cbn [thirdT]. rewrite B3,C3. rewrite (fill_above z r U2 U3 U4 us E). cbn [List.firstn norm List.map upF upT]. cbv zeta.
 unfold lin3ya0_z_w48_fast.upF in Up. apply both in Up. destruct Up as (_ & Up). pose proof (above_len z r) as L.
 assert (F:forall f,nextF f U4 ((U3-9)/4) Norm=fronts U4 (above z r) 0) by (intro f;rewrite get_eq in C4;exact (cut_front_any _ _ _ _ _ _ C4)).
 rewrite F. cbn [lin3xe2_reg.endT]. pose proof (fronts_in U4 (above z r) z 0 L) as H. cbn [List.skipn] in H. change (markZ U4 (above z r) 0) with ((U4-9)/4)%Z in H. unfold norm in H. rewrite H. cbn [Nat.add].
 unfold frontT in Fr. rewrite Fr.
 assert (R:rowT k (scaleT k) 0 U4 ((U3-9)/4) Norm (getE k (scaleT k) (table k (scaleT k) (3+z)) 2)=true).
 { cbn [rowT]. pose proof C4 as C. assert (N:(9<=?U4)%Z=true /\ (U4<?(U3-9)/4)%Z=true) by (rewrite get_eq,cut_e in C4;unfold lin3ya0_z_w48_c_w12_level.cutT in C4;repeat rewrite Bool.andb_true_iff in C4;tauto). destruct N as (N & J). rewrite N,J,B4. exact C. }
 change (S (S (S z))) with (3+z). rewrite R. pose proof (up_tail k (scaleT k) (table k (scaleT k) (3+z)) U4 (above z r) z 0 L) as K. cbn [List.skipn] in K. apply K. intros j Hj. apply (all_in _ _ Up). apply List.in_seq. lia.
Qed.
Theorem paid_rows k z r : Nat.leb 3 (length (gCut r))=true -> gW r=Paid -> frontT (row 2 r) (above z r) z &&& levelF k z (scaleT k) (callZ r) (row 0 r) (row 1 r) (row 2 r) (above z r)=true ->
 lin3ya1_wide.rowsW k z ((gC r-12)/4) (lin3xs4_over.prodOf r)=true.
Proof.
 intros L W Rw. destruct (cut3 _ L) as (U2 & U3 & U4 & us & E). unfold lin3ya1_wide.rowsW,lin3xs4_over.prodOf,lin3xs4_over.secK. fold (callZ r). rewrite W. cbn [pTwo pRows fst snd lin3xs4_over.thirdK secT]. unfold row in *. rewrite E in Rw|-*. cbn [List.nth List.tl] in *.
 apply both in Rw. destruct Rw as (Fr & Rw). unfold levelF in Rw. cbv zeta in Rw. rewrite get_eq in Rw at 1. do 6 (apply both in Rw;let A:=fresh "A" in destruct Rw as (Rw & A)). rewrite Rw,A4.
 fold (norm (U4::us)). apply (rest_tail k z r U2 U3 U4 us _ E Fr). unfold restF. cbv zeta. unfold bigT in Rw. replace (9<=?U2)%Z with true by (symmetry;apply Z.leb_le;apply Z.leb_le in Rw;lia). rewrite A3,A2,A1,A0. exact A.
Qed.
Lemma zero_mod k U M X : lin3ya3_z_exv_num.zeroRowS k U M X=true -> (U mod 4=?0)%Z=true.
Proof. unfold lin3ya3_z_exv_num.zeroRowS. repeat rewrite Bool.andb_true_iff. tauto. Qed.
Theorem zero_rows k z r : Nat.leb 3 (length (gCut r))=true -> gW r=Low2 -> frontT (row 2 r) (above z r) z=true -> lin3ya3_z_exv_num.zeroRowS k (row 0 r) (callZ r+1)%Z (scaleT k)=true ->
 restF k z (scaleT k) (row 0 r) (row 1 r) (row 2 r) (above z r)=true -> snd (pTwo (lin3xs4_over.prodOf r))=SZero /\ lin3ya3_z_xu1_four.zeroT2M k z (scaleT k) ((gC r-12)/4)%Z (row 0 r) (pRows (lin3xs4_over.prodOf r))=true.
Proof.
 intros L W Fr Zr Re. destruct (cut3 _ L) as (U2 & U3 & U4 & us & E). pose proof (zero_mod _ _ _ _ Zr) as M.
 unfold lin3xs4_over.prodOf,lin3xs4_over.secK. rewrite W,M. cbn [pTwo pRows snd]. split;[reflexivity|]. fold (callZ r). unfold lin3ya3_z_xu1_four.zeroT2M. cbv zeta. rewrite Zr.
 assert (H:List.map fst (List.map (fun U=>(U,Norm)) us)=us) by (rewrite List.map_map;exact (List.map_id us)).
 assert (A:above z r=List.skipn 2 (U3::U4::us)++tiesFrom (z-length (List.skipn 2 (U3::U4::us))) (List.last (U3::U4::us) 0%Z)) by (unfold above;rewrite E;reflexivity).
 unfold row in *. rewrite E in Fr,Re|-*. cbn [List.tl List.map fst List.nth] in *. rewrite H. cbn [lin3xs4_over.thirdK fst]. rewrite A in Fr,Re. rewrite Fr. exact Re.
Qed.
End WidthS.
