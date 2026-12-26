(* lin3ya6_prows (stage lin3ya6): THE ROW PART OF THE CHECKER prodB.  Two statements, one per root class, and their tests.  The row test itself is lin3ya2_wstate.rowsK (width an argument).
     rowsDirect : rows with EntryB and RowsOK for every front of the root;     rowsAgain : rows whose row two is walked once more (EntryAgain), RowsOK from front FE.
     stateT  : the rows by states (paid, tall, tie, odd, spent, carry), first date of row two C;     stateA : the same with row two one date later: marker 0 saved (raised test), or row two unpaid and marker 0 gone (lin3ya6_gone.raise_low).
     oldT, oldA : the rows of the old product (secT, tailT, zeroT2M).    rowsT = stateT or oldT, rowsA = stateA or oldA.
     rowsK_in : what lin3ya2's row test accepts, lin3ya8's accepts, so its soundness has no cap on the level.
     zero_B : the old zero row two as EntryB (lin3ya3_z_xs4_tails.zero_entry stops at the site of a root; here before the root).   Level a variable, no cap. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3e83_law lin3e671_law lin3e668_law lin3e653_start lin3e223_place lin3x05_guard lin3x05_pass lin3x05_shape lin3f27_link lin3f27_fold lin3i48_shape lin3i48_level lin3e786_switch lin3e786_test lin3e786_fields lin3w12_rowg lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3ya0_z_w48_c_w17_rest lin3ya0_z_ex4_root.
From L3 Require lin3xs4_rows lin3xs4_parts lin3ya3_z_xs4_rows lin3ya3_z_xs4_parts lin3ya3_z_xs4_product lin3ya3_z_xs4_four lin3ya3_z_xs4_fourA lin3ya3_z_xs4_tails lin3ya3_z_exv_two lin3ya3_z_exv_num lin3xi2_spent lin3xi2_visit lin3xi2_face lin3ya0_z_xi2_face lin3xs6_z_xi2_link lin3f34_rows lin3e766_view lin3e572_depth lin3e572_real lin3e565_tail lin3e774_inside lin3e437_six lin3e554_source lin3e570_row.
From L3 Require lin3xu0_row lin3xu0_arr lin3xu0_arrive lin3xu0_level lin3ya8_z_xu0_level lin3xu8_pass lin3xu8_arr lin3ya8_z_xu8_entry lin3ya8_z_xt0_tall lin3xt0_rows lin3w11_rows lin3ya2_wrow lin3ya2_wstate lin3exv_dates lin3exv_edge lin3f68_mark lin3xe2_reg lin3xe2_rows.
From L3 Require lin3ya6_parts lin3ya6_bare lin3ya6_again lin3ya6_rows lin3ya6_gone.
From L3 Require Import lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num lin3xs4_reg lin3ya3_z_xs4_reg lin3xu1_four lin3ya3_z_xu1_four.
From L3 Require Import lin3xu0_state lin3ya8_z_xu0_state lin3xu0_kind lin3ya8_z_xu0_kind lin3xu0_reg.
From L3 Require lin3ya0_width.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation upperP := lin3e223_place.upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation RowsOK := lin3ya3_z_xs4_product.RowsOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := lin3ya3_z_xs4_parts.SecondOK.
Local Notation EntryB := lin3ya6_parts.EntryB.
Local Notation EntryAgain := lin3ya6_parts.EntryAgain.
Local Notation quietL us := (List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) us).
Local Notation noCarryL := lin3xu8_pass.noCarry.
Local Notation okPaid := lin3xu0_arr.okPaid.
Local Notation rowsK2 := lin3ya2_wstate.rowsK.
Definition rowsDirect (n0 z:nat) : Prop := exists ws,EntryB n0 z ws /\ forall f,RowsOK n0 z f ws.
Definition rowsAgain (n0 z:nat) : Prop := exists ws ws1,EntryAgain n0 z ws ws1 /\ RowsOK n0 z FE ws1.
(* the arrival: row two bare at 0 mod 4 over a paid row three and quiet rows, or any other row two but a tie over the rows of lin3xu8 *)
Definition arrB (rows:list (Z*rstate)) : bool := match rows with
 | (_,Carry)::(_,s3)::us => okPaid s3 &&& quietL us
 | _ => lin3xu8_arr.newT rows end.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Lemma rowK_in k e X b U M kd : lin3ya2_wstate.rowK k e X b U M kd=true -> lin3ya8_z_xu0_kind.rowK k e X b U M kd=true.
Proof. exact (fun H=>H). Qed.
Theorem rowsK_in k X tb us : forall j b M,rowsK2 k X tb j b M us=true -> lin3ya8_z_xu0_kind.rowsK k X tb j b M us=true.
Proof. intros j b M H. exact H. Qed.
Definition fillR (z:nat) (F:Z) (t:ProdLevel) : list (Z*rkind) := lin3xe2_reg.fill (3+z) (F+1)%Z (rowsAll t).
Definition endF (vs:list (Z*rstate)) : bool := lin3w48_c_w12_level.isF1 (List.last (rowsFr FE vs) FE).
Definition stateT (k z:nat) (F:Z) (t:ProdLevel) : bool := let X:=scaleT k in let us:=fillR z F t in let tb:=table k X (3+z) in let vs:=statesK (F+1)%Z us in
 Nat.leb 2 z &&& arrB vs &&& endF vs &&& rowsK2 k X (getE k X tb) 0 false (F+1)%Z us.
Definition stateA (k z:nat) (F:Z) (t:ProdLevel) : bool := let X:=scaleT k in let us:=fillR z F t in let tb:=table k X (3+z) in let vs:=statesK (F+1)%Z us in
 Nat.leb 2 z &&& arrB vs &&& endF vs &&& (if headIs lin3ya6_gone.lowS vs then rowsK2 k X (getE k X tb) 0 false (F+1)%Z us else rowsK2 k X (getE k X tb) 0 true (F+1)%Z us).
Definition oldT (k z:nat) (F:Z) (t:ProdLevel) : bool := match snd (pTwo t) with SZero => zeroT2M k z (scaleT k) F (fst (pTwo t)) (pRows t)
 | _ => secT k (scaleT k) F (fst (pTwo t)) (snd (pTwo t)) &&& tailT k z (scaleT k) (fst (pTwo t)) (secF (fst (pTwo t)) (snd (pTwo t))) (pRows t) end.
Definition oldA (k z:nat) (F:Z) (t:ProdLevel) : bool := match snd (pTwo t) with
 | SPaid => secT k (scaleT k) F (fst (pTwo t)) SPaid &&& tailT k z (scaleT k) (fst (pTwo t)) (secF (fst (pTwo t)) SPaid) (pRows t) | _ => false end.
Definition rowsT (k z:nat) (F:Z) (t:ProdLevel) : bool := if oldT k z F t then true else stateT k z F t.
Definition rowsA (k z:nat) (F:Z) (t:ProdLevel) : bool := if oldA k z F t then true else stateA k z F t.
Section Level.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation X := (scaleT k).
Local Notation T := (dP (lin3e584_row.profile k (S z))).
Hypothesis Kz : k=z+7.
Lemma w7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma wB : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
(* rows given by their links: the end of lin3ya8_z_xu0_level.rows_ok, for any links *)
Theorem links_rows b us f : 2<=z -> length us=3+z -> lin3xu0_level.lowCarry us=true -> List.last (rowsFr f us) f=F1 -> Facts k 0 us ->
 lin3ya8_z_xt0_tall.linksAt 10%Z (dP (lin3xu0_row.rD k 0)) (f,3) (rowsV k 0 b us) (List.map (fun g=>(g,3)) (rowsFr f us)) -> RowsOK n0 z f (rowsV k 0 b us).
Proof.
 intros Z2 Ln Lc La Fs Lk. pose proof w7 as K.
 assert (Lv:length (rowsV k 0 b us)=3+z).
 { rewrite <-Ln. clear. generalize 0,b. induction us as [|[U st] us IH];intros j c;[reflexivity|]. cbn [rowsV length]. f_equal. apply IH. }
 split;[exact Lv|]. split.
 - rewrite (lin3xu0_level.old_rows k z K),<-Ln. pose proof (lin3xu0_level.rowsV_grow k us K 0 b Fs) as G. assert (Co:lin3xu0_level.costs k 0 b us<=lin3xu0_level.cost k 0 true+lin3xu0_level.cost k 1 true+lin3xu0_level.cost k 2 true) by (eapply lin3ya8_z_xu0_level.costs_low;eassumption).
   assert (Sm:16*(lin3xu0_level.cost k 0 true+lin3xu0_level.cost k 1 true+lin3xu0_level.cost k 2 true)<=T) by (eapply lin3ya8_z_xu0_level.sum_small;eassumption). lia.
 - exists 3. intros lo hi Lo Hi. change (Pnx (upperP k)) with (dP (lin3xu0_row.rD k 0)) in Hi|-*.
   pose proof (lin3ya8_z_xt0_tall.links_ok _ _ _ _ _ lo hi Lk) as Ok. rewrite Lv in Ok. change (dP (lin3xu0_row.rD k 0)) with (Pnx (upperP k)) in Ok at 1.
   rewrite (lin3i48_shape.scale_top k z) in Ok. specialize (Ok ltac:(clear - Lo;lia) ltac:(clear - Hi;lia)).
   rewrite lin3xt0_rows.last_map,La in Ok. exact Ok.
Qed.
Lemma arr_low us : arrB us=true -> lin3xu0_level.lowCarry us=true.
Proof.
 intro H. destruct us as [|[U2 s2] us];[discriminate H|]. destruct us as [|[U3 s3] us];[destruct s2;discriminate H|].
 destruct s2;try exact (lin3xu8_arr.new_low _ H). unfold arrB in H. apply both in H. destruct H as (O & Q).
 unfold lin3xu0_level.lowCarry. destruct us as [|[U4 s4] us];[reflexivity|]. cbn [List.skipn]. clear O.
 induction ((U4,s4)::us) as [|[U s] l IH];[reflexivity|]. cbn [List.forallb snd] in Q|-*. apply andb_prop in Q. destruct Q as (Q0 & Q). rewrite (IH Q). destruct s;try reflexivity;discriminate Q0.
Qed.
Lemma arr_head us : arrB us=true -> headIs (fun s=>match s with Tie => false | _ => true end) us=true.
Proof. intro H. destruct us as [|[U2 s2] us];[discriminate H|]. destruct s2;try reflexivity. exact (lin3xu8_arr.new_head _ H). Qed.
Lemma arr_flats us : arrB (flats us)=arrB us.
Proof.
 destruct us as [|[U2 s2] us];[reflexivity|]. destruct s2;try exact (lin3xu8_arr.new_flats _). destruct us as [|[U3 s3] us];[reflexivity|].
 change (arrB (flats ((U2,Carry)::(U3,s3)::us))) with (okPaid (flat s3) &&& quietL (flats us)). rewrite flats_quiet. destruct s3;reflexivity.
Qed.
(* the states behind the row test *)
Theorem states_of F b t : Z.of_nat (finalK k)=F -> (b=true -> raisedOK k 0) -> let us:=fillR z F t in let tb:=table k X (3+z) in
 arrB (statesK (F+1)%Z us)=true -> endF (statesK (F+1)%Z us)=true -> rowsK2 k X (getE k X tb) 0 b (F+1)%Z us=true ->
 exists vs,flats vs=statesK (F+1)%Z us /\ length vs=3+z /\ arrB vs=true /\ Facts k 0 vs /\ forall f,(b=true -> f<>FV) -> List.last (rowsFr f vs) f=F1 /\
  lin3ya8_z_xt0_tall.linksAt 10%Z (dP (lin3xu0_row.rD k 0)) (f,3) (rowsV k 0 b vs) (List.map (fun g=>(g,3)) (rowsFr f vs)).
Proof.
 intros EF Rs us tb Ar Fr Rw. pose proof w7 as K. pose proof (scale_ok k) as EX.
 destruct (rowsK_states _ _ _ _ _ _ _ (rowsK_in _ _ _ _ _ _ _ Rw)) as (vs & Rv & Ef). rewrite <-Ef in Ar,Fr. rewrite arr_flats in Ar. unfold endF in Fr. rewrite flats_front in Fr.
 assert (Ln:length vs=3+z) by (rewrite <-flats_len,Ef,states_len;unfold us,fillR;rewrite lin3xe2_reg.fill_len;reflexivity).
 assert (EM:Z.of_nat (lin3xu0_row.rM k 0)=(F+1)%Z) by (change (lin3xu0_row.rM k 0) with (S (finalK k));lia).
 assert (G:forall f,(b=true -> f<>FV) -> Facts k 0 vs /\ lin3ya8_z_xt0_tall.linksAt (10+Z.of_nat 0)%Z (dP (lin3xu0_row.rD k 0)) (f,3) (rowsV k 0 b vs) (List.map (fun g=>(g,3)) (rowsFr f vs))).
 { intros f Nf. exact (rows_sound k X _ K (Z.le_refl _) EX (fun j=>get_eq k X (3+z) j) vs 0 b (F+1)%Z f ltac:(lia) EM Rs Nf Rv). }
 exists vs. split;[exact Ef|]. split;[exact Ln|]. split;[exact Ar|]. split;[exact (proj1 (G FE ltac:(discriminate)))|]. intros f Nf. split;[|exact (proj2 (G f Nf))].
 pose proof (arr_head vs Ar) as Hd. rewrite (front_free vs f FE Hd). destruct vs as [|[U2 s2] vs0];[discriminate Hd|]. cbn [rowsFr] in Fr|-*.
 rewrite (last_any _ _ f FE). destruct (List.last _ FE);try discriminate Fr;reflexivity.
Qed.
Lemma tall_paid (l1 l2:list (Z*rstate)) U3 : Facts k 1 ((U3,lin3xu0_state.Tall)::l1) -> Facts k 1 ((U3,Paid)::l1).
Proof. exact (fun H=>H). Qed.
Theorem entry_of vs : 1<=z -> length vs=3+z -> arrB vs=true -> Facts k 0 vs -> EntryB n0 z (rowsV k 0 false vs).
Proof.
 intros Z1 Ln Ar Fs. destruct vs as [|[U2 s2] [|[U3 s3] us]];[discriminate Ln|clear - Ln Z1;cbn [length] in Ln;lia|]. cbn [length] in Ln.
 assert (Dc:s2=Carry \/ s2<>Carry) by (destruct s2;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]). destruct Dc as [->|N2].
 - unfold arrB in Ar. apply both in Ar. destruct Ar as (O3 & Q).
   destruct s3;try discriminate O3;exact (lin3ya6_bare.bare_entry n0 z Kz Z1 U2 U3 us ltac:(lia) Q Fs).
 - assert (Nw:lin3xu8_arr.newT ((U2,s2)::(U3,s3)::us)=true) by (destruct s2;try exact Ar;exfalso;exact (N2 eq_refl)). clear Ar.
   cbn [lin3xu8_arr.newT] in Nw. apply both in Nw. destruct Nw as (A2 & A3). assert (N1:s2<>Tie) by (intros ->;discriminate A2).
   cbn [Facts] in Fs. destruct Fs as (F2 & _ & _ & F). pose proof (lin3xu0_arr.head_law n0 z Kz Z1 s2 N1 N2 F2) as S2.
   assert (E:rowsV k 0 false ((U2,s2)::(U3,s3)::us)=rowV k 0 false s2::rowsV k 1 false ((U3,s3)::us)) by (destruct s2;try reflexivity;exfalso;exact (N2 eq_refl)). rewrite E. clear E.
   assert (Dd:s3=Carry \/ s3<>Carry) by (destruct s3;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]). destruct Dd as [->|N3].
   + destruct us as [|[U4 s4] us];[discriminate A3|]. apply both in A3. destruct A3 as (O4 & Nu). cbn [length] in Ln.
     exact (lin3ya6_rows.rows_carry n0 z Kz Z1 _ U3 U4 s4 us ltac:(lia) Nu O4 F S2).
   + assert (Nu:noCarryL us=true) by (destruct s3;try exact A3;exfalso;exact (N3 eq_refl)). exact (lin3ya6_rows.rows_plain n0 z Kz Z1 _ U3 s3 us ltac:(lia) Nu N3 F S2).
Qed.
Theorem again_entry vs : 1<=z -> C mod 4=3 -> length vs=3+z -> arrB vs=true -> Facts k 0 vs -> EntryAgain n0 z (rowsV k 0 false vs) (rowsV k 0 true vs).
Proof.
 intros Z1 M Ln Ar Fs. destruct vs as [|[U2 s2] [|[U3 s3] us]];[discriminate Ln|clear - Ln Z1;cbn [length] in Ln;lia|]. cbn [length] in Ln.
 assert (Dc:s2=Carry \/ s2<>Carry) by (destruct s2;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]). destruct Dc as [->|N2].
 - unfold arrB in Ar. apply both in Ar. destruct Ar as (O3 & Q).
   destruct s3;try discriminate O3;exact (lin3ya6_rows.again_bare n0 z Kz Z1 U2 U3 us ltac:(lia) Q Fs).
 - assert (Nw:lin3xu8_arr.newT ((U2,s2)::(U3,s3)::us)=true) by (destruct s2;try exact Ar;exfalso;exact (N2 eq_refl)). clear Ar.
   cbn [lin3xu8_arr.newT] in Nw. apply both in Nw. destruct Nw as (A2 & A3). assert (N1:s2<>Tie) by (intros ->;discriminate A2).
   cbn [Facts] in Fs. destruct Fs as (F2 & _ & _ & F). pose proof (lin3xu0_arr.head_law n0 z Kz Z1 s2 N1 N2 F2) as S2. pose proof (lin3ya6_rows.raised_law n0 z Kz Z1 s2 M N1 N2 F2) as S3.
   assert (E:forall b,rowsV k 0 b ((U2,s2)::(U3,s3)::us)=rowV k 0 b s2::rowsV k 1 false ((U3,s3)::us)) by (intro b;destruct s2;try reflexivity;exfalso;exact (N2 eq_refl)). rewrite !E. clear E.
   apply (lin3ya6_rows.again_pass n0 z Kz Z1 _ _ _ M S2 S3).
   assert (Dd:s3=Carry \/ s3<>Carry) by (destruct s3;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]). destruct Dd as [->|N3].
   + destruct us as [|[U4 s4] us];[discriminate A3|]. apply both in A3. destruct A3 as (O4 & Nu). cbn [length] in Ln.
     apply lin3ya8_z_xu8_entry.pass_carry;try assumption;lia.
   + assert (Nu:noCarryL us=true) by (destruct s3;try exact A3;exfalso;exact (N3 eq_refl)). apply lin3ya8_z_xu8_entry.pass_plain;try assumption;lia.
Qed.
Theorem stateT_sound F t : Z.of_nat (finalK k)=F -> stateT k z F t=true -> rowsDirect n0 z.
Proof.
 intros EF H. unfold stateT in H. cbv zeta in H. do 3 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.leb_le in H.
 destruct (states_of F false t EF ltac:(discriminate) A1 A0 A) as (vs & _ & Ln & Ar & Fs & G). exists (rowsV k 0 false vs). split;[exact (entry_of vs ltac:(clear - H;lia) Ln Ar Fs)|].
 intro f. destruct (G f ltac:(discriminate)) as (La & Lk). exact (links_rows false vs f H Ln (arr_low vs Ar) La Fs Lk).
Qed.
Theorem stateA_sound F t : Z.of_nat (finalK k)=F -> C mod 4=3 -> (contact k<=15*4^Z.of_nat (upperP k))%Z -> stateA k z F t=true -> rowsAgain n0 z.
Proof.
 intros EF M X15 H. unfold stateA in H. cbv zeta in H. do 3 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.leb_le in H. pose proof w7 as K.
 pose proof (lin3ya6_gone.raised_two k K M ltac:(pose proof wB;lia) X15) as Rs. destruct (headIs lin3ya6_gone.lowS _) eqn:Hl.
 - destruct (states_of F false t EF ltac:(discriminate) A1 A0 A) as (vs & Ef & Ln & Ar & Fs & G). exists (rowsV k 0 false vs),(rowsV k 0 true vs). split;[exact (again_entry vs ltac:(clear - H;lia) M Ln Ar Fs)|].
   destruct (G FE ltac:(discriminate)) as (La & Lk). refine (links_rows true vs FE H Ln (arr_low vs Ar) La Fs _).
   rewrite <-Ef in Hl. rewrite (flats_head lin3ya6_gone.lowS vs eq_refl) in Hl. destruct vs as [|[U2 s2] vs];[discriminate Hl|]. cbn [headIs] in Hl.
   cbn [Facts] in Fs. destruct Fs as (F2 & V2 & _ & _). pose proof (lin3ya6_gone.raise_low k 0 K ltac:(clear - K;lia) s2 U2 FE Hl F2 V2 Rs ltac:(discriminate)) as L1. change (10+Z.of_nat 0)%Z with 10%Z in L1.
   cbn [rowsV rowsFr List.map] in Lk|-*. cbv zeta in Lk|-*. pose proof (rowV_size k 0 true s2) as Sz. cbn [lin3ya8_z_xt0_tall.linksAt] in Lk|-*.
   destruct (rowV k 0 false s2) as [[[[d0 r0] u0] m0] v0]. destruct (rowV k 0 true s2) as [[[[d1 r1] u1] m1] v1]. destruct Lk as (_ & _ & Lr). exact (conj Sz (conj L1 Lr)).
 - destruct (states_of F true t EF (fun _=>Rs) A1 A0 A) as (vs & _ & Ln & Ar & Fs & G). exists (rowsV k 0 false vs),(rowsV k 0 true vs). split;[exact (again_entry vs ltac:(clear - H;lia) M Ln Ar Fs)|].
   destruct (G FE ltac:(discriminate)) as (La & Lk). exact (links_rows true vs FE H Ln (arr_low vs Ar) La Fs Lk).
Qed.
(* THE OLD ROWS *)
Theorem zero_B Xz U2 U3 U4 us : 1<=z -> lin3e83_law.pK k=Xz -> Z.of_nat (horizonX k)=U2 -> lin3xi2_spent.zeroTwo k ->
 lin3e774_inside.trainPrice (lin3e437_six.secondD k) (lin3e570_row.rowPrice (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k)) ->
 lin3ya0_z_w48_c_w17_rest.restT k z Xz U2 U3 U4 us=true -> EntryB n0 z (lin3xi2_face.rowsZ k z).
Proof.
 intros Z1 EX E2 Sp Tp Rs src Start Nx. pose proof w7 as K.
 destruct (lin3ya0_z_ex4_root.rest_shape n0 z Xz U2 U3 U4 us Kz EX E2 Rs) as (X3 & T3 & F4 & Ab).
 assert (Tl:lin3ya3_z_xs4_parts.TailLaw n0 z (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)).
 { split;[exact (lin3ya0_z_w48_c_w17_rest.level_entry k z Xz U2 U3 U4 us K Kz EX E2 Rs)|]. split.
   - intros t u r0 R0 U I. exact (lin3i48_shape.info_shape k t u r0 z R0 U Kz X3 T3 F4 Ab I).
   - intros u r0 R0 U I. exact (lin3i48_level.info_shape_ice k u r0 z R0 U Kz X3 T3 F4 Ab I). }
 destruct (lin3ya3_z_xs4_parts.to_two n0 z Kz Z1 (Z.le_refl _) _ Tl src Nx) as (mid & X0 & R1 & Top & Bt).
 destruct (lin3ya0_z_xi2_face.third_cut k z Xz U2 U3 U4 us K Kz EX E2 Rs) as (Yh & Cut).
 pose proof Sp as (M4 & Xm & Bx & Toll & _ & _ & _ & _ & C5). cbv zeta in *.
 set (A:=rowsRuns (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) X0).
 assert (Row:rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) X0=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (lin3e653_start.horizonY k) (lin3e565_tail.thirdLength (horizonX k)) A).
 { rewrite (lin3i48_shape.retry_row _ _ _ _ A);[reflexivity|]. right. destruct Cut as [E|Pc];[exfalso;clear - E Yh;lia|exact Pc]. }
 rewrite Row in Bt. clear Row.
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 ltac:(clear - Bx;lia)) ltac:(assert (3<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP (lin3e437_six.secondD k)))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia);clear - C5 H;lia) Tp Toll Yh Bt)
   as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns (lin3xi2_face.rowsZ k z) X0).
 { unfold A,lin3xi2_visit.extraTwo. cbv zeta. rewrite (lin3i48_shape.retry_row _ _ _ _ _ Cut).
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ (proj1 Sp))). reflexivity. }
 rewrite Ex in Ar,Re. exists m1,X0. split;[exact (progress_trans _ _ _ _ R1 Run1)|]. split;[exact Top|exact (conj Ar (conj Re Logic.I))].
Qed.
Theorem oldT_sound F t : 1<=z -> Z.of_nat (finalK k)=F -> oldT k z F t=true -> rowsDirect n0 z.
Proof.
 intros Z1 EF H. pose proof (scale_ok k) as EX. pose proof w7 as K. unfold oldT in H. destruct (snd (pTwo t)) eqn:Kd.
 5:{ unfold zeroT2M in H. cbv zeta in H. do 2 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). apply front_ok in H. rewrite rest_eq in R.
   destruct (lin3ya3_z_exv_num.zero_facts_short k _ _ _ K EX EF R0) as (E2 & Zt & _ & Ch). pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
   eexists. split;[exact (zero_B _ _ _ _ _ Z1 EX E2 Zt Tp R)|]. intro f. exact (lin3ya3_z_xs4_four.zero_rows_free n0 z Kz Z1 f _ _ _ _ _ EX E2 Zt R H). }
 all:apply both in H;destruct H as (Se & Tl);destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2);
  eexists;(split;[exact (lin3ya6_parts.rows_old n0 z w2 _ Kz Z1 S2 T1)|]);intro f;exact (lin3ya3_z_xs4_parts.rows_compose n0 z f w2 _ _ (So f) T2).
Qed.
(* row two paid, one date later: lin3ya3_z_xs4_four.second_ok_occ up to contact 15 X *)
Theorem second_ok15 Xz F U2 : 1<=z -> C mod 4=3 -> (contact k<=15*4^Z.of_nat (upperP k))%Z -> lin3e83_law.pK k=Xz -> Z.of_nat (finalK k)=F -> Z.of_nat (horizonX k)=U2 ->
 lin3ya0_z_w48_c_w12_level.cutT k 0 U2 (F+1) Xz=true -> lin3w48_c_w12_level.bigT k U2=true -> SecondOK n0 z FE (lin3x05_pass.secondOcc k) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf U2)).
Proof.
 intros Z1 M X15 EX EF V2 Lv B2. pose proof wB as BB. pose proof w7 as K. assert (L':12<=C) by (clear - BB;lia).
 assert (Gw:16*rowsGrow [lin3x05_pass.secondOcc k]<=16*rowsGrow [lin3i48_shape.secondRow k]+T).
 { unfold lin3x05_pass.secondOcc,lin3i48_shape.secondRow. cbv zeta. rewrite (lin3xs4_rows.final_more n0 L' M). eapply lin3xs4_rows.grow_more;[exact Kz|exact Z1|exact (lin3v18_second.horizon_final k K)|reflexivity]. }
 destruct (lin3ya6_gone.raised_two k K M ltac:(clear - BB;lia) X15) as [S0|G].
 + assert (Sv:0<lin3e659_bound.wideMarker (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (S (finalK k))).
   { apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;split;[lia|]|exact S0]. unfold lin3e668_law.finalCall. assert (1<=(C-12)/4) by (apply Nat.div_le_lower_bound;lia). lia. }
   pose proof (lin3ya3_z_exv_two.row_twoS k Xz F U2 K EX V2 EF Lv B2 Sv FE) as R2.
   eapply lin3ya3_z_xs4_rows.second_ok_free;[reflexivity|exact Gw|]. unfold lin3x05_pass.secondOcc. cbv zeta. rewrite (lin3xs4_rows.final_more n0 L' M). exact R2.
 + split;[exact Gw|]. destruct (lin3ya3_z_xs4_fourA.two_spent k Xz F U2 K EX EF Lv B2 V2 G) as (_ & Bf & Gd).
   intros lo hi Lo Hi. unfold lin3x05_pass.secondOcc in Hi|-*. cbv zeta in Hi|-*. rewrite (lin3xs4_rows.final_more n0 L' M) in Hi|-*. cbn [lin3f27_fold.rowsGrow] in Hi.
   apply (lin3xs6_z_xi2_link.link_gone 10 (lin3e437_six.secondD k) _ _ _ _ (FE,3)).
   * apply Gd;[discriminate|change (dP (lin3e437_six.secondD k)) with (Pnx (upperP k));cbn [length];clear - Lo;lia|change (dP (lin3e437_six.secondD k)) with (Pnx (upperP k));clear - Hi;lia].
   * rewrite Bf. apply lin3ya3_z_xs4_rows.link_nil.
Qed.
Theorem oldA_sound F t : 1<=z -> Z.of_nat (finalK k)=F -> C mod 4=3 -> (contact k<=15*4^Z.of_nat (upperP k))%Z -> oldA k z F t=true -> rowsAgain n0 z.
Proof.
 intros Z1 EF M X15 H. pose proof (scale_ok k) as EX. pose proof w7 as K. unfold oldA in H. destruct (snd (pTwo t)) eqn:Kd;try discriminate H.
 apply both in H. destruct H as (Se & Tl2). destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & _). destruct (tail_ok n0 z Kz _ _ _ E2 Tl2) as (T1 & T2).
 cbn [secT] in Se. apply both in Se. destruct Se as (B & Ct). rewrite cut_e in Ct. destruct (second_paid k X F _ K EX EF B Ct) as (V2 & So & _).
 assert (Tl:lin3e786_switch.secondToll k=true).
 { destruct (lin3ya0_z_w48_c_w12_level.cut_facts k 0 (Z.to_nat (fst (pTwo t))) (S (finalK k)) (fst (pTwo t)) (F+1)%Z X K EX ltac:(clear - V2;lia) ltac:(clear - EF;lia) Ct) as (h & Eh & S0 & H1 & _).
   exact (proj1 (proj2 (proj2 (lin3w11_rows.second_cut k h K S0 H1)))). }
 pose proof (lin3xs4_rows.second_law_three n0 z Kz Z1 So Tl) as S3. exists (w2::lin3xe2_rows.tailX k z),(lin3x05_pass.secondOcc k::lin3xe2_rows.tailX k z). split.
 - intros src Start Nx. destruct (lin3ya6_parts.rows_old n0 z w2 _ Kz Z1 S2 T1 src Start Nx) as (c & X0 & R1 & Top & At). exists c,X0. split;[exact R1|]. split;[exact Top|]. split;[exact At|].
   pose proof (lin3ya6_again.any_again k (rowsRuns (lin3xe2_rows.tailX k z) X0) K M ltac:(pose proof wB as BB;clear - BB;lia)) as A. rewrite (proj2 S2),(proj2 S3) in A. exact A.
 - exact (lin3ya3_z_xs4_parts.rows_compose n0 z FE _ _ _ (second_ok15 X F _ Z1 M X15 EX EF V2 Ct B) T2).
Qed.
Theorem rowsT_sound F t : 1<=z -> Z.of_nat (finalK k)=F -> rowsT k z F t=true -> rowsDirect n0 z.
Proof. intros Z1 EF H. unfold rowsT in H. destruct (oldT k z F t) eqn:O;[exact (oldT_sound F t Z1 EF O)|exact (stateT_sound F t EF H)]. Qed.
Theorem rowsA_sound F t : 1<=z -> Z.of_nat (finalK k)=F -> C mod 4=3 -> (contact k<=15*4^Z.of_nat (upperP k))%Z -> rowsA k z F t=true -> rowsAgain n0 z.
Proof. intros Z1 EF M X15 H. unfold rowsA in H. destruct (oldA k z F t) eqn:O;[exact (oldA_sound F t Z1 EF M X15 O)|exact (stateA_sound F t EF M X15 H)]. Qed.
End Level.
End WidthS.
