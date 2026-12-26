From L3 Require lin3xt0_rows lin3xt0_krow lin3w37_chain lin3v23_low lin3e699_guard lin3e729_caller lin3v23_rowt lin3v23_chain lin3v23_rows lin3w48_c_w14_dec lin3f34_entry lin3e221_loop lin3w48_c_w24_two lin3e648_initial lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e765_back lin3e768_choose lin3e671_law lin3e668_law lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3f34_rows lin3i04_rows lin3i23_rows lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w11_rows lin3w12_guards lin3w12_rowg lin3w36_third lin3w54_third lin3w54_spent lin3w54_wlevel lin3w54_wfast lin3xd7_root lin3v18_second lin3v18_facew lin3e566_law lin3e41_fin lin3e565_tail lin3e586_gain lin3w48_c_w36_test lin3w48_c_w18_low lin3w48_c_w12_level lin3w48_c_w11_tests lin3xe2_row lin3xe2_rows lin3e83_law lin3xe2_test lin3xe2_num lin3xt0_tall lin3xt0_num lin3i48_shape lin3w48_c_w24_two lin3w24_tight lin3w35_second lin3e729_ready lin3e729_row lin3f57_third lin3f58_third lin3f59_rows lin3e648_initial lin3e763_facts lin3e668_law lin3e735_plain lin3e695_line lin3f61_toll lin3v18_second.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xe2_rows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation linksAt := lin3xt0_tall.linksAt.
Local Notation tallT := lin3xt0_num.tallT.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
(* lin3xt0_knum (stage lin3xt0): THE CHILD'S ROWS THREE AND UP FROM NUMBERS, any mix of paid (Old Norm), met deadline (Old Norm) and TALL rows; the row index i is a variable (i+6<=k), the induction is over the list.
   Same table and same tests as lin3xt0_rows (rowTT / thirdTT); the kinds OddU and EvenU are refused (kidKind): the child has no reading of an unpaid row three and up here.
   kid_rest: the tests give lin3v23_chain.childRowsR, the rows part (KidRows shape) of lin3xs4_kid, for any margin and front behind row two. *)
Import lin3xt0_rows.
Local Notation rowFront4 := lin3v23_rowt.rowFront4.
Local Notation rowsFront4 := lin3v23_rowt.rowsFront4.
Local Notation kidFacts := lin3xt0_krow.kidFacts.
Local Notation kidRow := lin3xt0_krow.kidRow.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation limitAt := lin3e653_find.limitAt.
Definition kidKind (kd:tkind) : bool := match kd with Old lin3xe2_num.Norm | Tall => true | _ => false end.
Definition rowR k a : lin3f27_fold.rowD := lin3f34_rows.rowOf (profile k a) (amount k a) (ud k a) (md k a).
Lemma slot_mod u U : Z.of_nat u=U -> 9<=u -> (u-9) mod 4=slotOf U.
Proof.
 intros <- N. unfold slotOf. replace (Z.of_nat u-9)%Z with (Z.of_nat (u-9)) by lia. change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod. symmetry. apply Nat2Z.id.
Qed.
Lemma cut_front d r u m U M fr kd : Z.of_nat u=U -> Z.of_nat m=M -> 9<=u -> u<m -> kidKind kd=true -> rowFront4 d r u m (returnFields d r u) fr=nextT fr U M kd.
Proof.
 intros EU EM N J Kd. rewrite (lin3w48_c_w14_dec.front_cut4 d r u m fr N J),(slot_mod _ _ EU N).
 destruct kd as [[| |]|];try discriminate Kd;[|reflexivity]. cbn [nextT lin3xe2_num.nextF]. rewrite (proj2 (Z.ltb_lt U M)) by lia. reflexivity.
Qed.
Lemma tie_front d r u U fr : Z.of_nat u=U -> 9<=u -> rowFront4 d r u u (returnFields d r u) fr=nextT fr U U (Old lin3xe2_num.Norm).
Proof.
 intros EU N. rewrite (lin3w48_c_w14_dec.front_tie4 d r u fr N),(slot_mod _ _ EU N). cbn [nextT lin3xe2_num.nextF]. rewrite Z.ltb_irrefl. cbn [negb andb]. reflexivity.
Qed.
(* a cut row of either kind: safe one date earlier, toll at the half marker, marker 0 under AP one date before the deadline *)
Lemma cut_kind k j X u U M m kd e : 7<=k -> pK k=X -> Z.of_nat m=M -> u=Z.to_nat U -> e=direct k X j ->
 (match kd with Tall => tallT k e U M X | _ => bigT k U &&& cutE e U M X end)=true ->
 bigT k U=true /\ exists h,u=S h /\ Z.of_nat u=U /\ safeN k j h /\ zeroN k j (m-1) /\ 9<=u /\ u<m /\ (forall d r,isRow k j d r -> (tollL (dP d)<=rowPrice d r (S h))%Z).
Proof.
 intros K EX EM Eu -> T. destruct kd as [kd|].
 - apply lin3xe2_num.both in T. destruct T as (B & T). split;[exact B|]. rewrite lin3w48_fast.cut_e in T. pose proof (lin3w48_c_w12_level.cutT_low _ _ _ _ _ T) as Lo.
   destruct (lin3w48_c_w12_level.cut_facts k j u m U M X K EX ltac:(lia) EM T) as (h & Eh & S0 & H1 & _ & _ & Zr & N & J).
   exists h. split;[exact Eh|]. split;[lia|]. split;[exact S0|]. split;[exact Zr|]. split;[exact N|]. split;[exact J|].
   intros d r R. exact (row_paid k j d r (S h) K R H1).
 - unfold lin3xt0_num.tallT in T. apply lin3xe2_num.both in T. destruct T as (B & T). split;[exact B|]. pose proof (lin3xt0_num.tall_low _ _ _ _ T) as Lo.
   destruct (lin3xt0_num.tall_facts k j u m U M X K EX ltac:(lia) EM T) as (h & Eh & S0 & H1 & Zr & N & J).
   exists h. split;[exact Eh|]. split;[lia|]. split;[exact S0|]. split;[exact Zr|]. split;[exact N|]. split;[exact J|].
   intros d r R. exact (lin3w48_c_w24_two.row_toll k j d r (S h) (S h/2) K R (half_le _) H1).
Qed.
Lemma kind_test k X i U M kd e : kidKind kd=true -> rowTT k X i U M kd e=true ->
 (match kd with Tall => tallT k e U M X | _ => bigT k U &&& cutE e U M X end)=true \/ (kd=Old lin3xe2_num.Norm /\ (9<=U)%Z /\ U=M).
Proof.
 intros Kd T. destruct kd as [[| |]|];try discriminate Kd;cbn [rowTT lin3xe2_num.rowT] in T;[|left;exact T].
 apply lin3xe2_num.both in T. destruct T as (N9 & T). apply Z.leb_le in N9. destruct (U<?M)%Z;[left;exact T|right].
 apply lin3xe2_num.both in T. destruct T as (T & _). apply lin3xe2_num.both in T. destruct T as (_ & T). apply Z.eqb_eq in T. auto.
Qed.
Theorem kid_up k X i U M kd fr : 7<=k -> i+6<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> Z.of_nat (md k i)=M -> kidKind kd=true -> rowTT k X i U M kd (direct k X (S (S i)))=true ->
 Z.of_nat (ud k i)=U /\ 9<=ud k i /\ kidRow k (rowR k i) /\ lin3f34_rows.rowNormal (rowR k i) /\ rowFront4 (profile k i) (amount k i) (ud k i) (md k i) (returnFields (profile k i) (amount k i) (ud k i)) fr=nextT fr U M kd.
Proof.
 intros K I Kb EX EM Kd T. destruct (up_rowT k X i U M kd K I Kb EX EM T) as (_ & V & N & _). split;[exact V|]. split;[exact N|].
 destruct (kind_test _ _ _ _ _ _ _ Kd T) as [T'|(-> & N9 & E)].
 - destruct (cut_kind k (S (S i)) X (ud k i) U M (md k i) kd _ K EX EM ltac:(lia) eq_refl T') as (B & h & Eh & _ & S0 & Zr & _ & J & Pr).
   pose proof (row_profile k i K I) as R. pose proof (Pr _ _ R) as Pd. rewrite <-Eh in Pd.
   assert (Rd:lin3e729_row.readyRow (profile k i) (amount k i) (3+i) (ud k i) (md k i)).
   { destruct i as [|a].
     - exact (lin3e729_ready.ready_higher k 0 _ (S (k-7)) _ _ K ltac:(lia) (lin3e648_initial.fourth_facts k (k-7) ltac:(lia)) (fun _=>eq_refl)).
     - exact (lin3e729_ready.ready_higher k (S a) _ (k-S a-6) _ _ K ltac:(lia) (lin3e763_facts.generated_facts k (S a) (k-S a-6) ltac:(lia) ltac:(lia)) (fun H=>ltac:(discriminate H))). }
   destruct (Rd J) as (_ & _ & Ra & _ & _ & Mk). pose proof R as (_ & El & Ek & EP & _).
   split;[|split;[right;exact Pd|exact (cut_front _ _ _ _ _ _ fr kd V EM N J Kd)]].
   split;[exact N|]. right. exists (3+i). split;[lia|]. unfold lin3xt0_krow.kidFacts.
   split;[exact El|]. split;[exact Ek|]. split;[exact EP|]. split;[exact Ra|]. split;[exact Mk|]. split;[pose proof (lin3xe2_num.big_up _ _ _ V B);lia|]. split;[exact J|]. split;[exact Pd|exact (row_zero k (S (S i)) _ _ _ K R Zr)].
 - assert (Em:md k i=ud k i) by lia. unfold rowR,lin3f34_rows.rowOf. rewrite Em. split;[split;[exact N|left;reflexivity]|]. split;[left;apply le_n|].
   replace M with U by exact E. exact (tie_front _ _ _ U fr V N).
Qed.
Theorem kid_three k X U M kd fr : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> kidKind kd=true -> thirdTT k X U M kd (direct k X 1)=true ->
 lin3e768_choose.extra k=false /\ Z.of_nat (horizonY k)=U /\ 9<=horizonY k /\ kidRow k (lin3f34_rows.thirdRow k) /\ lin3f34_rows.rowNormal (lin3f34_rows.thirdRow k) /\
 rowsFront4 fr [lin3f34_rows.thirdRow k]=nextT fr U M kd.
Proof.
 intros K EX EM Kd T. assert (T':(match kd with Tall => tallT k (direct k X 1) U M X | _ => bigT k U &&& cutE (direct k X 1) U M X end)=true) by (destruct kd as [[| |]|];try discriminate Kd;exact T).
 destruct (cut_kind k 1 X (Z.to_nat U) U M _ kd _ K EX EM eq_refl eq_refl T') as (B & h & Eh & VU & S0 & Zr & N & J & Pr).
 pose proof (row_third k K) as R. pose proof (Pr _ _ R) as Pd. change (dP (d4K k 0 0 0)) with (PL k 3) in Pd.
 destruct (lin3xt0_num.third_date k h K ltac:(rewrite <-Eh;exact J) S0 Pd) as (Eu & Ex). change (PL k 3) with (dP (d4K k 0 0 0)) in Pd. rewrite <-Eu in Pd. rewrite <-Eh in Eu. rewrite <-Eu in VU,N,J.
 destruct (lin3e729_ready.ready_third k _ _ K (computed_second k K) (computed_third k K) J) as (_ & _ & _ & _ & _ & Mk). pose proof R as (_ & El & Ek & Ep & _).
 split;[exact Ex|]. split;[exact VU|]. split;[exact N|]. rewrite (lin3f58_third.third_row_eq k K). unfold lin3f34_rows.rowOf.
 split;[|split;[right;exact Pd|cbn [lin3v23_rowt.rowsFront4];exact (cut_front _ _ _ _ _ _ fr kd VU EM N J Kd)]].
 split;[exact N|]. right. exists 2. split;[lia|]. unfold lin3xt0_krow.kidFacts.
 split;[exact El|]. split;[exact Ek|]. split;[exact Ep|]. split;[exact (lin3f57_third.third_rapid k ltac:(lia))|]. split;[exact Mk|]. split;[pose proof (lin3xe2_num.big_up _ _ _ VU B);lia|]. split;[exact J|]. split;[exact Pd|exact (row_zero k 1 _ _ _ K R Zr)].
Qed.
Theorem kid_list k X tb : 7<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> (forall j,tb j=direct k X j) ->
 forall us i M fr,i+length us+5<=k -> Z.of_nat (md k i)=M -> List.forallb (fun p=>kidKind (snd p)) us=true -> upTT k X tb i M us=true ->
 let ws:=List.map (rowR k) (List.seq i (length us)) in
 List.Forall (kidRow k) ws /\ List.Forall lin3f34_rows.rowNormal ws /\ rowsFront4 fr ws=List.last (upFT fr M us) fr.
Proof.
 intros K Kb EX Tb. induction us as [|[U kd] us IH];intros i M fr I EM Kd T.
 - exact (conj (List.Forall_nil _) (conj (List.Forall_nil _) eq_refl)).
 - cbn [upTT length List.forallb snd] in T,I,Kd. apply Bool.andb_true_iff in Kd. destruct Kd as (Kd & Kds). apply lin3xe2_num.both in T. destruct T as (T & Tr). rewrite Tb in T.
   destruct (kid_up k X i U M kd fr K ltac:(lia) Kb EX EM Kd T) as (V & N & A & B & F).
   assert (EM':Z.of_nat (md k (S i))=((U-9)/4)%Z) by (rewrite md_next;exact (length_at _ _ V N)).
   destruct (IH (S i) _ (nextT fr U M kd) ltac:(lia) EM' Kds Tr) as (A' & B' & F').
   cbn [length List.seq List.map upFT]. cbv zeta. split;[exact (List.Forall_cons _ A A')|]. split;[exact (List.Forall_cons _ B B')|].
   rewrite lin3i48_level.last_cons. rewrite <-F'. unfold rowR at 1,lin3f34_rows.rowOf at 1. cbn [lin3v23_rowt.rowsFront4]. rewrite F. reflexivity.
Qed.
Lemma rear_list k z : 7<=k -> k=z+7 -> lin3e768_choose.extra k=false -> lin3f34_entry.rearRows k z=lin3f34_rows.thirdRow k::List.map (rowR k) (List.seq 0 (S z)).
Proof.
 intros K Kz Ex. unfold lin3f34_entry.rearRows. cbv zeta. rewrite Ex. replace (k-7-z) with 0 by lia. unfold lin3f34_rows.shiftRows. rewrite List.app_nil_r.
 cbn [List.seq List.map]. rewrite <-List.seq_shift,List.map_map. reflexivity.
Qed.
Theorem kid_dec n z X U3 k3 us f2 : let k:=lin3e221_loop.level n in k=z+7 -> (Z.of_nat k<=1000000)%Z -> pK k=X -> kidKind k3=true -> List.forallb (fun p=>kidKind (snd p)) us=true ->
 thirdTT k X U3 (Z.of_nat (thirdLength (horizonX k))) k3 (direct k X 1)=true -> length us=S z -> upTT k X (direct k X) 0 ((U3-9)/4) us=true ->
 List.last (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3::upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us) f2=F1 -> lin3xt0_krow.childDec5 n z f2.
Proof.
 intros k Kz Kb EX K3 Ku T3 Lu Tu La. assert (K:7<=k) by lia.
 destruct (kid_three k X U3 _ k3 f2 K EX eq_refl K3 T3) as (Ex & V3 & N3 & A3 & B3 & F3).
 assert (E4:Z.of_nat (md k 0)=((U3-9)/4)%Z) by (exact (length_at _ _ V3 N3)).
 destruct (kid_list k X _ K Kb EX (fun _=>eq_refl) us 0 _ (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ltac:(lia) E4 Ku Tu) as (A & B & F). rewrite Lu in A,B,F.
 pose proof (rear_list k z K Kz Ex) as RR. unfold lin3xt0_krow.childDec5. cbv zeta. fold k. rewrite RR.
 split;[exact Ex|]. split.
 { cbn [List.seq List.map] in B. rewrite <-List.seq_shift,List.map_map in B. inversion B as [|? ? B0 B1];subst.
   unfold lin3f34_entry.rearNormal. split;[intros _;exact B3|]. split;[intro H;rewrite Ex in H;discriminate H|]. split;[intro H;rewrite Ex in H;discriminate H|]. split;[intros _;exact B0|].
   replace (k-7-z) with 0 by lia. unfold lin3f34_rows.shiftRows. rewrite List.app_nil_r. exact B1. }
 split;[exact (List.Forall_cons _ A3 A)|].
 rewrite lin3i48_level.last_cons in La. rewrite <-F in La.
 destruct (lin3f34_rows.thirdRow k) as [[[[d r] u] m] v]. cbn [lin3v23_rowt.rowsFront4] in F3|-*. rewrite F3. exact (f_equal (fun f=>lin3f27_link.afterGaps f 5) La).
Qed.
Theorem kid_rest lowa lowb n z hh cb mg3 fr3 X U3 k3 us : let k:=lin3e221_loop.level n in k=z+7 -> (Z.of_nat k<=1000000)%Z -> pK k=X -> (22<=mg3<=23)%Z -> 2*hh<=8*lin3e699_guard.lastTurn k+42 ->
 kidKind k3=true -> List.forallb (fun p=>kidKind (snd p)) us=true ->
 thirdTT k X U3 (Z.of_nat (thirdLength (horizonX k))) k3 (direct k X 1)=true -> length us=S z -> upTT k X (direct k X) 0 ((U3-9)/4) us=true ->
 List.last (nextT fr3 U3 (Z.of_nat (thirdLength (horizonX k))) k3::upFT (nextT fr3 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us) fr3=F1 ->
 exists fo ws yhi,lin3w37_chain.childRowsW lowa lowb n z hh cb mg3 fr3 fo yhi ws.
Proof.
 intros k Kz Kb EX Mg Hh K3 Ku T3 Lu Tu La. do 3 eexists. apply lin3w37_chain.rows_paidW.
 exact (lin3xt0_krow.child_rows5 lowa lowb n z hh cb mg3 fr3 Kz Mg (lin3v23_low.low_floorR lowa lowb n z hh cb Kz Hh) ltac:(lia) (kid_dec n z X U3 k3 us fr3 Kz Kb EX K3 Ku T3 Lu Tu La)).
Qed.
