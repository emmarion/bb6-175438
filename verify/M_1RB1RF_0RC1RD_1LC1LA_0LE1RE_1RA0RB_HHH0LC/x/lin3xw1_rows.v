(* lin3xw1_rows (stage lin3xw1): THE CHILD'S ROWS FROM THREE UP, from their kinds alone.
   kid_links : any stretch of rows none of which is Carry is a link of the child (rowsLink4), by induction; its last front is kidFs.
   kid_top   : the last three dates 2, 3, 1 mod 4 (topDates) leave front F1 behind five gaps, whatever comes in.
   extra_no  : row three paid, tied or odd -> lin3e768_choose.extra k = false (row three unpaid at an EVEN date shifts every row above it: no child law, named in lin3xw1_cover).
   kid_rows  : rows three and up -> KidRowsG (lin3ya4_genp), any margin 22..23 and any front below: the child's row coordinate, SPENT rows four and up included (this was the open item of lin3ya4_genp).
   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3v22_rows lin3f55_class lin3f59_rows lin3e640_edge lin3e640_stop lin3e735_train lin3e725_tag lin3i48_shape lin3xw1_row lin3ya4_gen lin3ya4_genp lin3ya4_prop lin3ya8_z_xt0_krow lin3xs6_z_v23_rowt lin3v23_rowt lin3xt0_knum lin3xu0_level lin3xu8_pass lin3ya8_z_xu8_entry lin3xv6_cover lin3xv6_kind lin3xv6_link lin3xu0_row lin3xu0_state lin3v23_low lin3xs4_kid lin3w48_c_w14_dec lin3e768_choose lin3e786_test lin3z07_rows22 lin3v05_band lin3v22_cap lin3e684_depth lin3f63_eight lin3f58_third lin3f34_entry lin3f34_rows lin3xe2_rows lin3xs6_z_v23_chain lin3e671_law lin3e668_law lin3e223_place lin3i48_level lin3f27_fold lin3f27_link lin3e714_train lin3xs6_z_f10_guard lin3f50_ten lin3xs6_z_f50_ten lin3f49_tail lin3f35_data lin3e735_read lin3e762_edge lin3e584_row lin3e221_loop lin3e653_start lin3ya0_width.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xw1_row.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsLink4 := lin3xs6_z_v23_rowt.rowsLink4.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation level := lin3e221_loop.level.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Fixpoint kidFs (k j len:nat) (f:lin3f27_link.front) : lin3f27_link.front := match len with 0 => f | S len' => kidFs k (S j) len' (kidF k j f) end.
Definition kidVs (k j len:nat) : list lin3f27_fold.rowD := List.map (kidV k) (List.seq j len).
Definition Plain (k j len:nat) : Prop := forall i,j<=i<j+len -> Good k i /\ kindOf k i<>Carry.
Theorem kid_links k : 7<=k -> forall len j mg fr lo hi,j+len+3<=k -> Plain k j len -> (1<=mg)%Z -> 64<=lo ->
 Z.to_nat (mg+2*Z.of_nat len-536870912)+(liftP len (dP (rD k j))+37)<=lo -> hi+rowsGrow (kidVs k j len)+3<=limit (dP (rD k j)) ->
 rowsLink4 mg (dP (rD k j)) fr lo hi (kidVs k j len) (kidFs k j len fr).
Proof.
 intro K. induction len as [|len IH];intros j mg fr lo hi Ln G M1 L64 Lo Hi.
 - exact (lin3xs6_z_v23_rowt.rows_link_of4 [] mg _ fr lo hi I).
 - unfold kidVs in *. cbn [List.seq List.map kidFs length lin3f27_fold.liftP] in *. destruct (G j ltac:(lia)) as (Gj & Nj).
   pose proof (lin3v22_rows.le_liftP len (Pnx (dP (rD k j)))) as LL.
   assert (Hi1:hi+rowsGrow [kidV k j]+3<=limit (dP (rD k j))).
   { destruct (kidV k j) as [[[[d r] u] m] v]. cbn [lin3f27_fold.rowsGrow] in Hi|-*. lia. }
   pose proof (kid_link k j mg fr lo hi K ltac:(lia) Gj Nj M1 L64 ltac:(lia) Hi1) as L1. pose proof (rowV_size k j false (kindOf k j)) as Sz. fold (kidV k j) in Sz.
   destruct (kidV k j) as [[[[d r] u] m] v] eqn:Ev. cbn in Sz. rewrite <-Sz in L1,Hi|-*.
   refine (lin3ya8_z_xt0_krow.link4_cons mg d r u m v fr _ _ lo hi _ L1 _).
   destruct len as [|len]; [exact (lin3xs6_z_v23_rowt.rows_link_of4 [] _ _ _ _ _ I)|].
   rewrite Sz,<-(lin3xu0_row.row_next_size k j K ltac:(lia)). pose proof (lin3f27_fold.botMg_bound v) as B.
   apply IH;[lia|intros i Hi2;apply G;lia|lia|exact L64| |].
   + rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)). lia.
   + rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)). pose proof (lin3f27_link.limit_mono (dP d) (Pnx (dP (rD k j))) ltac:(rewrite Sz;unfold Pnx;lia)) as LM. cbn [lin3f27_fold.rowsGrow] in Hi. lia.
Qed.

(* ---- the list as a list of row states *)
Lemma vs_is k : forall len j,(forall i,j<=i<j+len -> kindOf k i<>Carry) -> rowsV k j false (rowsK k j len)=kidVs k j len.
Proof.
 induction len as [|len IH];intros j N;[reflexivity|]. rewrite rowsK_S. unfold kidVs. cbn [rowsV List.seq List.map]. fold (kidVs k (S j) len). fold (kidV k j). f_equal.
 replace (isCarry (kindOf k j)) with false by (specialize (N j ltac:(lia));destruct (kindOf k j);try reflexivity;exfalso;exact (N eq_refl)). apply IH. intros i I'. apply N. lia.
Qed.
Lemma none_of k : forall len j,(forall i,j<=i<j+len -> kindOf k i<>Carry) -> lin3xu8_pass.noCarry (rowsK k j len)=true.
Proof.
 induction len as [|len IH];intros j H;[reflexivity|]. rewrite rowsK_S. unfold lin3xu8_pass.noCarry. cbn [List.forallb snd]. apply andb_true_intro. split;[|apply IH;intros i I';apply H;lia].
 specialize (H j ltac:(lia)). destruct (kindOf k j);try reflexivity. exfalso. exact (H eq_refl).
Qed.
Lemma costs_none k : forall us j,lin3xu8_pass.noCarry us=true -> lin3xu0_level.costs k j false us=0.
Proof.
 induction us as [|[U st] us IH];intros j N;[reflexivity|]. unfold lin3xu8_pass.noCarry in N. cbn [List.forallb snd] in N. apply andb_true_iff in N. destruct N as (N1 & N2). cbn [lin3xu0_level.costs lin3xu0_level.cost].
 destruct st;try discriminate N1;cbn [isCarry];exact (IH (S j) N2).
Qed.
(* ---- the last front *)
Lemma slot_two u a : 13<=u -> u mod 4=a -> (u-9) mod 4=(a+3) mod 4.
Proof.
 intros U A. pose proof (Nat.div_mod_eq u 4) as D. rewrite A in D. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as Ub. rewrite A in Ub.
 replace (u-9) with ((a+3)+(u/4-3)*4) by lia. apply Nat.Div0.mod_add.
Qed.
Lemma kidF_old k j f : 9<=rU k j -> kindOf k j=Tie \/ kindOf k j=Paid \/ kindOf k j=Tall -> Fact k j (kindOf k j) ->
 kidF k j f=if (match kindOf k j with Tie => lin3w48_c_w12_level.isF1 f | _ => false end) then lin3w12_guards.backF1 ((rU k j-9) mod 4) else lin3w12_rowg.frontOf ((rU k j-9) mod 4).
Proof.
 intros U H F. unfold kidF. destruct H as [H|[H|H]];rewrite H in F|-*;cbn [Fact] in F.
 - rewrite <-F. exact (lin3w48_c_w14_dec.front_tie4 _ _ _ f U).
 - exact (lin3w48_c_w14_dec.front_cut4 _ _ _ _ f U (proj1 F)).
 - exact (lin3w48_c_w14_dec.front_cut4 _ _ _ _ f U (proj1 F)).
Qed.
Lemma fs_split k : forall a j b f,kidFs k j (a+b) f=kidFs k (j+a) b (kidFs k j a f).
Proof. induction a as [|a IH];intros j b f;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add kidFs]. rewrite IH. replace (S j+a) with (j+S a) by lia. reflexivity. Qed.
Theorem kid_top k z f : k=z+7 -> 1<=z -> Plain k 1 (2+z) -> lin3xv6_cover.topDates k -> kidFs k 1 (2+z) f=F1.
Proof.
 intros Kz Z1 G (D0 & D1 & D2 & D3 & D4). replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 replace (2+z) with ((z-1)+3) by lia. rewrite fs_split. replace (1+(z-1)) with z by lia. set (g:=kidFs k 1 (z-1) f). cbn [kidFs].
 destruct (G z ltac:(lia)) as ((Ua & Fa & _) & _). destruct (G (S z) ltac:(lia)) as ((Ub & Fb & _) & Nb). destruct (G (S (S z)) ltac:(lia)) as ((Uc & Fc & _) & _).
 assert (Ka:kindOf k z=Tie \/ kindOf k z=Paid) by (destruct D3 as [E|E];[left;exact (proj2 (lin3xv6_cover.tie_kind k z) E)|right;exact (proj2 (lin3xv6_cover.kind_paid k z) E)]).
 assert (A:kidF k z g<>F1).
 { rewrite (kidF_old k z g ltac:(lia) ltac:(tauto) Fa),(slot_two (rU k z) 2 ltac:(lia) D0). destruct (match kindOf k z with Tie => _ | _ => false end);discriminate. }
 assert (B:kidF k (S z) (kidF k z g)=F1).
 { destruct (kindOf k (S z)) eqn:Ek.
   1,2,3:rewrite (kidF_old k (S z) _ ltac:(lia) ltac:(rewrite Ek;tauto) ltac:(rewrite Ek;exact Fb)),(slot_two (rU k (S z)) 3 ltac:(lia) D1),Ek.
   1,2:reflexivity.
   - destruct (kidF k z g);[reflexivity|exfalso;exact (A eq_refl)|reflexivity].
   - unfold kidF. rewrite Ek,D1. reflexivity.
   - unfold kidF. rewrite Ek. reflexivity.
   - exfalso. exact (Nb eq_refl). }
 rewrite B. pose proof (proj2 (lin3xv6_cover.tie_kind k (S (S z))) D4) as Kc. rewrite (kidF_old k (S (S z)) F1 ltac:(lia) (or_introl Kc) Fc),(slot_two (rU k (S (S z))) 1 ltac:(lia) D2),Kc. reflexivity.
Qed.
(* ---- row three at an odd date, paid or tied: the rows above keep their places *)
Theorem extra_no k : 7<=k -> kindOf k 1<>Spent -> kindOf k 1<>Carry -> lin3e768_choose.extra k=false.
Proof.
 intros K N1 N2. unfold lin3e768_choose.extra,lin3e768_choose.missing. cbv zeta. change (lin3e653_start.horizonY k) with (rU k 1). change (lin3e565_tail.thirdLength (lin3e653_start.horizonX k)) with (rM k 1).
 change (lin3e570_row.rowPrice (d4K k 0 0 0) (lin3e566_law.thirdValue k 0) (rU k 1)) with (price k 1). change (lin3e227_upper.tollL (dP (d4K k 0 0 0))) with (rowToll k 1).
 destruct (Nat.ltb_spec (rU k 1) (rM k 1)) as [L|L];[|reflexivity]. destruct (Nat.eqb_spec (rU k 1 mod 2) 0) as [E|E];[|reflexivity]. destruct (Z.ltb_spec (price k 1) (rowToll k 1)) as [T|T];[|reflexivity]. exfalso.
 unfold kindOf in N1,N2. destruct (Nat.eqb_spec (rU k 1) (rM k 1)) as [Q|_];[lia|]. destruct (Z.leb_spec (rowToll k 1) (price k 1)) as [Q|_];[lia|].
 destruct (Nat.odd (rU k 1)) eqn:O;[apply Nat.odd_spec in O;destruct O as (a & Ea);pose proof (Nat.div_mod_eq (rU k 1) 2);lia|]. destruct (_=?2);[exact (N1 eq_refl)|exact (N2 eq_refl)].
Qed.
Lemma third_old k : 7<=k -> lin3f34_rows.thirdRow k=lin3xu0_level.oldV k 1.
Proof. intro K. rewrite (lin3f58_third.third_row_eq k K). unfold lin3f34_rows.rowOf,lin3xu0_level.oldV. reflexivity. Qed.
Lemma above_old k i : lin3xt0_knum.rowR k i=lin3xu0_level.oldV k (S (S i)).
Proof. unfold lin3xt0_knum.rowR,lin3f34_rows.rowOf,lin3xu0_level.oldV. rewrite lin3xu0_row.up_date,lin3xu0_row.up_dead. reflexivity. Qed.
Lemma map_two (f g:nat -> lin3f27_fold.rowD) : (forall i,f i=g (S (S i))) -> forall len j,List.map f (List.seq j len)=List.map g (List.seq (S (S j)) len).
Proof. intro H. induction len as [|len IH];intro j;[reflexivity|]. cbn [List.seq List.map]. rewrite H,IH. reflexivity. Qed.
Lemma rear_old k z : 7<=k -> k=z+7 -> lin3e768_choose.extra k=false -> lin3f34_entry.rearRows k z=List.map (lin3xu0_level.oldV k) (List.seq 1 (2+z)).
Proof.
 intros K Kz Ex. rewrite (lin3xt0_knum.rear_list k z K Kz Ex),(third_old k K),(map_two _ _ (above_old k) (S z) 0). generalize (lin3xu0_level.oldV k). intro g. reflexivity.
Qed.
(* ---- THE ROW COORDINATE.  The sizes are those of lin3ya8_z_xt0_krow.child_rows5; only the list of rows is new. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e725_tag lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3f34_rows lin3f35_data lin3f49_tail lin3f50_ten lin3xs6_z_f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train lin3e735_read lin3e640_edge lin3e640_stop lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3xs6_z_f10_guard.
Local Open Scope nat_scope.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem rows_G la lb n z hh cb mg3 fr3 : let k:=level n in k=z+7 -> 1<=z -> (22<=mg3<=23)%Z -> 2*dP (lin3e584_row.profile k (S z))+64<=lin3xs6_z_v23_chain.low10R la lb n hh cb ->
 Plain k 1 (2+z) -> kindOf k 1<>Spent -> kidFs k 1 (2+z) fr3=F1 ->
 lin3ya4_gen.RowsG la lb n z hh cb mg3 fr3 F1 (lin3v22_cap.yhiOf n z) (kidVs k 1 (2+z)).
Proof.
 intros k Kz Z1 B LF G N3 Fo. assert (K:7<=k) by lia.
 assert (Ex0:lin3e768_choose.extra k=false) by (apply (extra_no k K N3);exact (proj2 (G 1 ltac:(lia)))).
 pose proof (rear_old k z K Kz Ex0) as RR.
 pose proof (lin3z07_rows22.rear_limit n z Kz Ex0) as RL. cbv zeta in RL. fold k in RL.
 unfold lin3ya4_gen.RowsG. cbv zeta. fold k. assert (E0:k-7-z=0) by lia. rewrite E0,Nat.add_0_r.
 set (lo:=lin3xs6_z_v23_chain.low10R la lb n hh cb) in *. set (D:=dP (lin3e584_row.profile k (S z))) in *.
 set (hi3:=limit (upperP k)+upperP k+2+finalCall (lin3e671_law.rootDate k)/2+S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)+horizonX k/2+3*Pnx (upperP k)+10) in *.
 assert (DT:128<=D) by (destruct (origin_basic k z K ltac:(lia)) as (_ & _ & L & _);exact L).
 assert (ZD:8*z+8<=D).
 { destruct (lin3v05_band.top_facts k z Kz) as (_ & HTz & _ & _ & Hzz & _). cbv zeta in HTz. fold D in HTz. clear -HTz Hzz. lia. }
 assert (P3D:Pnx (PL k 3)<=D).
 { unfold D. rewrite lin3e684_depth.price_at. change (Pnx (PL k 3)) with (PL k 4). replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply le_liftP. }
 pose proof (lin3f27_link.limit_mono (PL k 3) D ltac:(unfold Pnx in P3D;lia)) as LM3.
 set (ws:=kidVs k 1 (2+z)). assert (LW:length ws=2+z) by (unfold ws,kidVs;rewrite List.length_map,List.length_seq;reflexivity).
 assert (Fs:Facts k 1 (rowsK k 1 (2+z))) by (apply facts_K;intros i I1;exact (proj1 (G i I1))).
 assert (GR:rowsGrow ws<=rowsGrow (rearRows k z)).
 { rewrite RR. pose proof (lin3xu0_level.rowsV_grow k _ K 1 false Fs) as Gr. rewrite rowsK_len,(costs_none k _ 1 (none_of k _ 1 (fun i I1=>proj2 (G i I1)))),(vs_is k _ 1 (fun i I1=>proj2 (G i I1))),Nat.add_0_r in Gr. exact Gr. }
 assert (RL2:hi3+rowsGrow (rearRows k z)+3*D+Pnx D+40<=limit (PL k 3)) by (clear -RL;lia).
 assert (E3:dP (rD k 1)=PL k 3) by reflexivity.
 split;[exact Ex0|]. split.
 { rewrite <-Fo. change (Pnx (Pnx (upperP k))) with (dP (rD k 1)). apply (kid_links k K);[lia|exact G|lia|clear -LF;lia| |].
   - rewrite E3,lin3f63_eight.lift_PL. replace (2+z+3) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. fold D. clear -LF ZD B. lia.
   - fold ws. rewrite E3. clear -RL2 GR. lia. }
 split.
 { rewrite LW. change (Pnx (Pnx (upperP k))) with (PL k 3). rewrite lin3f63_eight.lift_PL. replace (2+z+3) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. reflexivity. }
 split;[exact GR|]. pose proof (mg_range ws mg3) as MR. rewrite LW in MR.
 destruct (origin_basic k z K ltac:(lia)) as (A & M & L & _). destruct (both_regular k (S z) ltac:(lia)) as [RA _].
 intros w Ex. assert (Ex2:=Ex). unfold tenFull in Ex2. cbv zeta in Ex2. rewrite Nat.add_0_r in Ex2. change (lastPhase 0) with 3 in Ex2. destruct Ex2 as (s & p & v0 & St & Band & Ten & Exa & LP).
 split.
 - pose proof (ten_form _ _ v0 w Ten Exa) as F.
   assert (Tg:pricesFit (lin3e584_row.profile k (S z)) (originR k z) 10 5).
   { refine (original_prices _ _ 10 A (Nat.lt_0_succ 9) (marker_room _ RA M) _).
     pose proof (LP : lastPrices (lin3e584_row.profile k (S z)) (originR k z) 3) as LP3. destruct LP3 as [_ V]. exact (V 9 ltac:(lia)). }
   destruct Tg as [Len _]. rewrite F. do 4 eexists. split;[reflexivity|]. rewrite last_length,Len. reflexivity.
 - refine (ten_guard0 _ _ _ F1 _ _ _ s p v0 w RA A M L (ten_word _ _ RA A M L LP) _ _ _ eq_refl _ _ _ _ St Band Ten Exa LP).
   + unfold rOK. lia.
   + unfold rOK. lia.
   + clear -LF. lia.
   + fold D. cbn [gapAdj]. clear -LF ZD MR B. lia.
   + fold D. clear -GR RL2 LM3. lia.
   + fold D. pose proof (lin3f27_link.limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LM. clear -GR RL2 LM3 LM. lia.
   + unfold lin3v22_cap.yhiOf. cbv zeta. fold k. rewrite E0,Nat.add_0_r. fold D hi3. clear -GR. lia.
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Theorem kid_rows la lb n0 z mg fr : let k:=level (S n0) in k=z+7 -> 1<=z -> lin3e786_test.secondOK k=true -> Plain k 1 (2+z) -> kindOf k 1<>Spent -> lin3xv6_cover.topDates k -> (22<=mg<=23)%Z ->
 lin3ya4_genp.KidRowsG n0 z la lb mg fr.
Proof.
 intros k Kz Z1 S2 G N3 Td Mg. split;[exact S2|]. intros hh cb Sz. exists F1,(kidVs k 1 (2+z)),(lin3v22_cap.yhiOf (S n0) z). split.
 - exact (rows_G la lb (S n0) z hh cb mg fr Kz Z1 Mg (lin3v23_low.low_floorR _ _ (S n0) z hh cb Kz (proj2 (proj2 Sz))) G N3 (kid_top k z fr Kz Z1 G Td)).
 - rewrite <-(vs_is k (2+z) 1 (fun i I1=>proj2 (G i I1))). change (rowsK k 1 (2+z)) with ((Z.of_nat (rU k 1),kindOf k 1)::rowsK k 2 (S z)).
   apply lin3ya8_z_xu8_entry.pass_plain;[exact Kz|exact Z1|apply rowsK_len|apply none_of;intros i I1;exact (proj2 (G i ltac:(lia)))|exact (proj2 (G 1 ltac:(lia)))|].
   exact (facts_K k (2+z) 1 (fun i I1=>proj1 (G i I1))).
Qed.
End WidthS.
