(* lin3ya4_rows, by hand (stage lin3ya4): THE CHILD'S ROWS FROM THREE UP, one test tailK for every stop, root and row two, over the base lin3ya0.
   Row three: paid (Norm), tall, or odd (OddU);  rows four and up: paid, tie or tall, each by itself.  A tall row needs no mark in the table: Norm is tried first, then tall.
   rows_kid : no level cap, no margin premise (22..23 is what every row two leaves), any front below.
   tail_shared : what the regular route's own test lin3ya3 tailT accepts with rows of these kinds, tailK accepts. *)
From L3 Require lin3ya0_z_w48_c_w36_test lin3xe2_row lin3xt0_kreg lin3xe2_reg lin3e653_start lin3e565_tail lin3e786_test lin3e584_row lin3f27_link lin3f27_fold lin3w48_c_w12_level lin3y03_num lin3w12_guards lin3w12_rowg lin3w48_c_w18_low lin3xe2_num lin3xe2_rows lin3xt0_krow lin3v22_cap lin3v23_low lin3e699_guard lin3w36_third lin3ya8_z_xs4_kid lin3ya4_odd lin3xs6_z_w37_chain lin3i48_level lin3v23_rowt lin3f34_rows lin3f34_entry lin3xt0_num lin3ya8_z_xt0_num lin3e83_law.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num.
From L3 Require lin3ya3_z_xs4_reg.
From L3 Require Import lin3xt0_rows lin3ya8_z_xt0_rows lin3xt0_reg lin3ya8_z_xt0_reg lin3xt0_knum lin3ya8_z_xt0_knum.
Import ListNotations.
From L3 Require lin3ya0_width.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation tallT := lin3ya8_z_xt0_num.tallT.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation pK := lin3e83_law.pK.
Local Notation KidRows := lin3ya8_z_xs4_kid.KidRows.
Definition kidT k X (i:nat) (U M:Z) (kd:rkind) (e:ent) : bool := match kd with Norm => if rowT k X i U M Norm e then true else tallT k e U M X | _ => false end.
Fixpoint upK k X (tb:nat->ent) (i:nat) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => kidT k X i U M kd (tb (S (S i))) &&& upK k X tb (S i) ((U-9)/4) us' end.
Definition oddK k (e:ent) (U M X:Z) : bool := if lin3ya0_z_w48_fast.oddRowE k e U M X then true else lin3ya3_z_xe2_test.oddRowS k e U M X.
Definition thirdK k X (U M:Z) (kd:rkind) (e:ent) : bool := match kd with
 | Norm => if bigT k U &&& cutE e U M X then true else tallT k e U M X | OddU => oddK k e U M X | EvenU => false end.
Definition tailK (k z:nat) (X U2:Z) (rows:list (Z*rkind)) : bool := match rows with nil => false | (U3,k3)::us =>
 let M4:=((U3-9)/4)%Z in let vs:=lin3xe2_reg.fill (S z) M4 us in let M3:=((U2-9)/4)%Z in let f3:=nextF F1 U3 M3 k3 in let tb:=table k X (3+z) in
 (9<=?U2)%Z &&& thirdK k X U3 M3 k3 (getE k X tb 1) &&& lin3xe2_reg.endT f3 (upF f3 M4 vs) &&& upK k X (getE k X tb) 0 M4 vs end.
Lemma tall_front k X U M e f : tallT k e U M X=true -> nextF f U M Norm=frontOf (slotOf U).
Proof.
 intro T. unfold lin3ya8_z_xt0_num.tallT in T. apply both in T. destruct T as (_ & T). apply lin3ya8_z_xt0_num.tall_low in T.
 unfold nextF. replace (U<?M)%Z with true by (symmetry;apply Z.ltb_lt;lia). reflexivity.
Qed.
Lemma cut_front_any k j U M X f : cutE (direct k X j) U M X=true -> nextF f U M Norm=frontOf (slotOf U).
Proof.
 intro T. rewrite lin3ya0_z_w48_fast.cut_e in T. unfold lin3ya0_z_w48_c_w12_level.cutT in T. repeat rewrite Bool.andb_true_iff in T.
 unfold nextF. replace (U<?M)%Z with true by (symmetry;tauto). reflexivity.
Qed.
Lemma upK_marks k X tb us : forall i M,upK k X tb i M us=true ->
 exists vs,length vs=length us /\ List.forallb (fun p=>kidKind (snd p)) vs=true /\ upTT k X tb i M vs=true /\ forall f,upFT f M vs=upF f M us.
Proof.
 induction us as [|[U kd] us IH];intros i M H.
 - exists nil. repeat split;reflexivity.
 - cbn [upK] in H. apply both in H. destruct H as (T & H). destruct (IH _ _ H) as (vs & L & Kd & Up & Fr). destruct kd;try discriminate T.
   unfold kidT in T. destruct (rowT k X i U M Norm (tb (S (S i)))) eqn:E.
   + exists ((U,Old Norm)::vs). split;[cbn [length];rewrite L;reflexivity|]. split;[exact Kd|]. split;[cbn [upTT rowTT];rewrite E;exact Up|].
     intro f. cbn [upFT nextT upF]. rewrite Fr. reflexivity.
   + exists ((U,Tall)::vs). split;[cbn [length];rewrite L;reflexivity|]. split;[exact Kd|]. split;[cbn [upTT rowTT];rewrite T;exact Up|].
     intro f. cbn [upFT nextT upF]. cbv zeta. rewrite Fr,(tall_front _ _ _ _ _ f T). reflexivity.
Qed.
Lemma third_mark k X U M : thirdK k X U M Norm (direct k X 1)=true ->
 exists k3,thirdTT k X U M k3 (direct k X 1)=true /\ (forall f f',nextT f U M k3=nextF f' U M Norm) /\ kidKind k3=true.
Proof.
 intro T. cbn [thirdK] in T. destruct (bigT k U &&& cutE (direct k X 1) U M X) eqn:E.
 - exists (Old Norm). split;[exact E|]. split;[|reflexivity]. intros f f'. apply both in E. destruct E as (_ & E). cbn [nextT]. rewrite !(cut_front_any _ _ _ _ _ _ E). reflexivity.
 - exists Tall. split;[exact T|]. split;[|reflexivity]. intros f f'. rewrite (tall_front _ _ _ _ _ f' T). reflexivity.
Qed.
Lemma odd_any k U M X : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> oddK k (direct k X 1) U M X=true -> Z.of_nat (horizonY k)=U /\ lin3w36_third.thirdOdd k.
Proof.
 intros K EX EM T. unfold oddK in T. destruct (lin3ya0_z_w48_fast.oddRowE k (direct k X 1) U M X) eqn:E.
 - rewrite lin3ya0_z_w48_fast.oddRow_e in E. exact (lin3ya0_z_w48_c_w36_test.thirdOdd_ok k U M X K EX EM E).
 - exact (third_oddS k U M X K EX EM T).
Qed.
Lemma odd_ok_third k : 7<=k -> lin3w36_third.thirdOdd k -> lin3xe2_rows.okThird k.
Proof.
 intros K O3. pose proof (lin3w36_third.extra_odd k O3) as Ex. destruct O3 as (Od & J & B & Cap & Tl & Pd & Ma & Mb). cbv zeta in *.
 right. split;[exact Ex|]. intros _. split;[exact (lin3xe2_row.ready_third k K J B)|].
 unfold lin3xe2_row.oddRow. split;[exact Od|]. split;[exact J|]. split;[exact Cap|]. split;[exact Tl|]. split;[exact Pd|exact (conj Ma Mb)].
Qed.
Lemma upTT_tb k X tb tb' vs : (forall j,tb j=tb' j) -> forall i M,upTT k X tb i M vs=true -> upTT k X tb' i M vs=true.
Proof. intros E i M H. rewrite <-(upTT_ext k X tb tb' E vs i M). exact H. Qed.
Theorem odd_dec n z X U3 us : let k:=level n in k=z+7 -> pK k=X -> oddK k (direct k X 1) U3 (Z.of_nat (thirdLength (horizonX k))) X=true ->
 List.forallb (fun p=>kidKind (snd p)) us=true -> length us=S z -> upTT k X (direct k X) 0 ((U3-9)/4) us=true ->
 List.last (oddFront U3::upFT (oddFront U3) ((U3-9)/4) us) F1=F1 -> lin3ya4_odd.childDecO n z /\ lin3xe2_rows.okTail k z.
Proof.
 intros k Kz EX T3 Ku Lu Tu La. assert (K:7<=k) by lia.
 destruct (odd_any k U3 _ X K EX eq_refl T3) as (V3 & O).
 assert (N3:9<=horizonY k) by (destruct O as (_ & _ & B & _);lia).
 assert (E4:Z.of_nat (lin3xe2_rows.md k 0)=((U3-9)/4)%Z) by (exact (lin3w48_c_w12_level.length_at _ _ V3 N3)).
 destruct (kid_list k X _ K (Z.le_refl _) EX (fun _=>eq_refl) us 0 _ (oddFront U3) ltac:(lia) E4 Ku Tu) as (A & B & F). rewrite Lu in A,B,F.
 pose proof (rear_list k z K Kz (lin3w36_third.extra_odd k O)) as RR.
 pose proof (up_listT k X _ K (Z.le_refl _) EX (fun _=>eq_refl) us 0 _ (oddFront U3) ltac:(lia) E4 Tu) as (Up & _). rewrite Lu in Up.
 split;[|split;[exact (odd_ok_third k K O)|intros a Ha;exact (Up a ltac:(lia))]].
 assert (E0:k-7-z=0) by lia.
 assert (RT:lin3f34_rows.fourthRow k::lin3f34_rows.behindRows k z=List.map (rowR k) (List.seq 0 (S z))).
 { unfold lin3f34_entry.rearRows in RR. cbv zeta in RR. rewrite (lin3w36_third.extra_odd k O),E0 in RR. unfold lin3f34_rows.shiftRows in RR. rewrite List.app_nil_r in RR. exact (f_equal (@List.tl _) RR). }
 assert (Lf:lin3w36_third.lowFr k=oddFront U3).
 { unfold lin3w36_third.lowFr,oddFront. rewrite <-V3. change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod. generalize (horizonY k mod 4). intro a. destruct (Nat.eqb_spec a 1) as [->|N];[reflexivity|]. destruct (Z.eqb_spec (Z.of_nat a) 1) as [E|_];[exfalso;apply N;lia|reflexivity]. }
 unfold lin3ya4_odd.childDecO. cbv zeta. fold k. rewrite RT,Lf. split;[exact O|].
 rewrite <-RT in B. split;[exact (List.Forall_inv B)|]. split;[exact (List.Forall_inv_tail B)|]. split;[exact A|].
 rewrite F. rewrite lin3i48_level.last_cons in La.
 exact (f_equal (fun f=>lin3f27_link.afterGaps f 5) La).
Qed.
Theorem rows_kid n z U2 rows : let k:=level n in k=z+7 -> Z.of_nat (horizonX k)=U2 -> lin3e786_test.secondOK k=true -> tailK k z (lin3y03_num.scaleT k) U2 rows=true ->
 forall mg fr la lb,(22<=mg<=23)%Z -> KidRows n z la lb mg fr.
Proof.
 intros k Kz E2 S2 T mg fr la lb Mg. assert (K:7<=k) by (clear - Kz;lia). pose proof (lin3y03_num.scale_ok k) as EX. unfold tailK in T. destruct rows as [|[U3 k3] us];[discriminate T|]. cbv zeta in T.
 rewrite get_eq in T. set (X:=lin3y03_num.scaleT k) in *. set (vs:=lin3xe2_reg.fill (S z) ((U3-9)/4)%Z us) in *.
 apply both in T. destruct T as (T & Tu). apply both in T. destruct T as (T & Te). apply both in T. destruct T as (N9 & T3). apply Z.leb_le in N9.
 assert (EM:Z.of_nat (thirdLength (horizonX k))=((U2-9)/4)%Z) by exact (lin3w48_c_w12_level.length_at _ _ E2 ltac:(clear - E2 N9;lia)).
 rewrite <-EM in T3,Te. set (M3:=Z.of_nat (thirdLength (horizonX k))) in *.
 destruct (upK_marks k X _ vs _ _ Tu) as (ws & Lw & Kw & Tw & Fw). assert (Ls:length ws=S z) by (rewrite Lw;apply lin3xe2_reg.fill_len).
 apply (upTT_tb k X _ (direct k X) ws (fun j=>get_eq k X (3+z) j)) in Tw.
 assert (La:forall f0 f,f0=nextF F1 U3 M3 k3 -> List.last (f0::upFT f0 ((U3-9)/4) ws) f=F1).
 { intros f0 f ->. pose proof (lin3xe2_reg.end_ok _ _ (f,3) Te) as E. rewrite last_map in E. rewrite Fw. exact E. }
 destruct k3;[| |discriminate T3].
 - destruct (third_mark k X U3 M3 T3) as (kt & T3' & Ft & Kt).
   destruct (tail_rest k z X U3 kt ws fr Kz (Z.le_refl _) EX T3' Ls Tw (La _ fr (Ft fr F1))) as (O & _).
   split;[exact (lin3xe2_rows.tail_entry k z Kz O)|]. split;[exact S2|]. intros hh cb Sz.
   exact (kid_rest la lb n z hh cb mg fr X U3 kt ws Kz (Z.le_refl _) EX Mg (proj2 (proj2 Sz)) Kt Kw T3' Ls Tw (La _ fr (Ft fr F1))).
 - destruct (odd_dec n z X U3 ws Kz EX T3 Kw Ls Tw (La _ F1 eq_refl)) as (De & O).
   split;[exact (lin3xe2_rows.tail_entry k z Kz O)|]. split;[exact S2|]. intros hh cb Sz.
   do 3 eexists. exact (lin3ya4_odd.child_rows_odd la lb n z hh cb mg fr Kz Mg (lin3v23_low.low_floorR la lb n z hh cb Kz (proj2 (proj2 Sz))) (Z.le_refl _) De).
Qed.
(* the regular tail test, shared *)
Definition kindsK (rows:list (Z*rkind)) : bool := match rows with nil => false | (_,k3)::us => match k3 with EvenU => false | _ => true end &&& List.forallb (fun p=>match snd p with Norm => true | _ => false end) us end.
Lemma upK_of k X tb us : forall i M,List.forallb (fun p=>match snd p with Norm => true | _ => false end) us=true -> upT k X tb i M us=true -> upK k X tb i M us=true.
Proof.
 induction us as [|[U kd] us IH];intros i M Kd H;[reflexivity|]. cbn [upT upK List.forallb snd] in *. apply Bool.andb_true_iff in Kd. destruct Kd as (Kd & Ks). apply both in H. destruct H as (A & B).
 destruct kd;try discriminate Kd. unfold kidT. rewrite A. exact (IH _ _ Ks B).
Qed.
Lemma fill_norm n : forall M us,List.forallb (fun p:Z*rkind=>match snd p with Norm => true | _ => false end) us=true -> List.forallb (fun p:Z*rkind=>match snd p with Norm => true | _ => false end) (lin3xe2_reg.fill n M us)=true.
Proof. induction n as [|n IH];intros M us H;[reflexivity|]. destruct us as [|[U kd] us];cbn [lin3xe2_reg.fill List.forallb snd] in *;[exact (IH _ nil eq_refl)|]. apply Bool.andb_true_iff in H. destruct H as (A & B). rewrite A. exact (IH _ us B). Qed.
Theorem tail_shared k z X U2 f2 rows : kindsK rows=true -> lin3ya3_z_xs4_reg.tailT k z X U2 f2 rows=true -> tailK k z X U2 rows=true.
Proof.
 intros Kd T. destruct rows as [|[U3 k3] us];[discriminate T|]. unfold kindsK in Kd. apply both in Kd. destruct Kd as (K3 & Ks). unfold lin3ya3_z_xs4_reg.tailT in T. unfold tailK. cbv zeta in T|-*.
 rewrite get_eq in T|-*. do 3 (apply both in T;let A:=fresh "A" in destruct T as (T & A)). rewrite T.
 assert (E:thirdK k X U3 ((U2-9)/4) k3 (direct k X 1)=true /\ nextF F1 U3 ((U2-9)/4) k3=nextF f2 U3 ((U2-9)/4) k3).
 { destruct k3;try discriminate K3;cbn [thirdK thirdT] in A1|-*;[|split;[unfold oddK;rewrite A1;destruct (lin3ya0_z_w48_fast.oddRowE k (direct k X 1) U3 ((U2-9)/4) X);reflexivity|reflexivity]]. rewrite A1. split;[reflexivity|]. apply both in A1. destruct A1 as (_ & A1). rewrite !(cut_front_any _ _ _ _ _ _ A1). reflexivity. }
 destruct E as (E1 & E2). rewrite E1,E2. cbv iota. rewrite A0. exact (upK_of _ _ _ _ _ _ (fill_norm _ _ _ Ks) A).
Qed.
End WidthS.
