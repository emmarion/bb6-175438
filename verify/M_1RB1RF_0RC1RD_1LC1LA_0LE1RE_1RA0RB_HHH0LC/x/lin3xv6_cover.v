(* lin3xv6_cover (stage lin3xv6): THE ROWS OF A REGULAR LEVEL AS ONE COVER THEOREM.
   rows_cover       : the rows alone give the arrival (EntryB) and the links (RowsOK, any front the root leaves on), or the level is in a named gap of its rows: ROWGAP k.
   rows_cover_again : the same for the occupied root at C = 3 mod 4, whose turn walks row two once more (EntryAgain): row two paid; row two unpaid is the coupling K3, by name.
   Every gap is a statement about integers of the level: dates rU, deadlines rM, prices, their residues mod 4.  No level cap, no number width, no boolean test, no premise about the stop or the root; the route enters only to exclude level 8 (a child level). *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e671_law lin3e668_law lin3e786_switch lin3e223_place lin3e570_row lin3e227_upper lin3f27_fold lin3f27_link lin3i48_shape lin3x05_guard lin3x05_shape lin3x05_pass lin3xs4_parts lin3xu0_row lin3xu0_arr lin3xu0_level lin3xu8_pass lin3exv_edge lin3exv_dates lin3w11_rows lin3ya3_z_xs4_product lin3ya8_z_xt0_tall lin3xt0_rows lin3ya8_z_xu0_level lin3ya8_z_xu8_entry lin3ya6_parts lin3xv6_entry lin3w12_rowg lin3w12_guards lin3w48_c_w12_level lin3xe2_num lin3e714_train lin3e584_row lin3e437_six lin3e554_source.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e20_zone lin3e9_unit lin3e573_order lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation RowsOK := lin3ya3_z_xs4_product.RowsOK.
Local Notation EntryB := lin3ya6_parts.EntryB.
Local Opaque lin3e227_upper.tollL AP valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
(* THE GAPS.  j <= k-5 is the row index: 0 = row two, .., k-5 = the top row. *)
Definition GAP_miss (k:nat) : Prop := exists j,j+5<=k /\ row_miss k j.
Definition GAP_edge (k:nat) : Prop := exists j,j+5<=k /\ row_edge k j.
Definition GAP_spent_high (k:nat) : Prop := exists j,j+5<=k /\ row_high2 k j.
Definition GAP_carry_high (k:nat) : Prop := exists j,j+5<=k /\ row_high0 k j.
Definition GAP_two_tie (k:nat) : Prop := rU k 0=rM k 0.
(* unpaid at a date 0 mod 4: the row above is visited once more *)
Definition carries (k j:nat) : Prop := rU k j<>rM k j /\ (price k j<rowToll k j)%Z /\ rU k j mod 4=0.
Definition paid (k j:nat) : Prop := rU k j<>rM k j /\ (rowToll k j<=price k j)%Z.
Definition GAP_carry_up (k:nat) : Prop := exists j,2<=j /\ j+5<=k /\ carries k j.
Definition GAP_carry_next (k:nat) : Prop := exists j,j<=1 /\ carries k j /\ ~paid k (S j).
Definition GAP_carry_tall (k:nat) : Prop := exists j,j<=1 /\ carries k j /\ paid k (S j) /\ gone_tall k (S j).
(* Q38, what is asked of the dates and not proved here *)
Definition topDates (k:nat) : Prop := rU k (k-7) mod 4=2 /\ rU k (k-6) mod 4=3 /\ rU k (k-5) mod 4=1 /\ (rU k (k-7)=rM k (k-7) \/ paid k (k-7)) /\ rU k (k-5)=rM k (k-5).
Definition ROWGAP_date (k:nat) : Prop := (exists j,j+5<=k /\ row_low k j) \/ ~topDates k.
Definition ROWGAP (k:nat) : Prop := GAP_miss k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ GAP_two_tie k \/ GAP_carry_up k \/ GAP_carry_next k \/ GAP_carry_tall k \/ ROWGAP_date k.
(* ---- the kinds in integers *)
Lemma kind_carry k j : kindOf k j=Carry <-> carries k j.
Proof.
 unfold kindOf,carries. destruct (Nat.eqb_spec (rU k j) (rM k j)) as [E|N];[split;[discriminate|intros (A & _);contradiction]|].
 destruct (Z.leb_spec (rowToll k j) (price k j)) as [T|T];[split;[discriminate|lia]|].
 destruct (Nat.odd (rU k j)) eqn:O.
 - split;[discriminate|]. intros (_ & _ & M). apply Nat.odd_spec in O. destruct O as (a & Ea). pose proof (Nat.div_mod_eq (rU k j) 4). lia.
 - rewrite <-Nat.negb_even in O. apply Bool.negb_false_iff in O. apply Nat.even_spec in O. destruct O as (a & Ea). pose proof (Nat.div_mod_eq (rU k j) 4). pose proof (Nat.mod_upper_bound (rU k j) 4 ltac:(lia)).
   destruct (Nat.eqb_spec (rU k j mod 4) 2) as [M|M];[split;[discriminate|lia]|]. split;[intros _|reflexivity]. lia.
Qed.
Lemma kind_paid k j : kindOf k j=Paid <-> paid k j.
Proof.
 unfold kindOf,paid. destruct (Nat.eqb_spec (rU k j) (rM k j)) as [E|N];[split;[discriminate|intros (A & _);contradiction]|].
 destruct (Z.leb_spec (rowToll k j) (price k j)) as [T|T];[split;[intros _;split;assumption|reflexivity]|].
 split;[destruct (Nat.odd (rU k j));[discriminate|destruct (_=?_);discriminate]|lia].
Qed.
Lemma kind_dec (a b:rstate) : a=b \/ a<>b. Proof. destruct a,b;(left;reflexivity) || (right;discriminate). Qed.
Lemma tall_dec k j : gone_tall k j \/ ~gone_tall k j.
Proof.
 unfold gone_tall. destruct (Z_lt_ge_dec (AP (dP (rD k j))) (valueAt (rD k j) (rR k j) (rM k j) 0)) as [A|A];[|right;lia].
 destruct (Nat.lt_ge_cases (rU k j/2) (lin3e659_bound.wideMarker (rD k j) (rR k j) (rU k j)+2)) as [B|B];[left;split;assumption|right;lia].
Qed.
Lemma tie_kind k j : kindOf k j=Tie <-> rU k j=rM k j.
Proof.
 unfold kindOf. destruct (Nat.eqb_spec (rU k j) (rM k j)) as [E|N];[split;[intros _;exact E|reflexivity]|]. split;[|contradiction].
 destruct (_<=?_)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_=?_);discriminate.
Qed.
Lemma rowsV_len k us : forall j b,length (rowsV k j b us)=length us.
Proof. induction us as [|[U st] us IH];intros j b;[reflexivity|]. cbn [rowsV length]. f_equal. apply IH. Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
(* level 8 is a child level: the top row has room for one raised deadline *)
Lemma z2 : 2<=z. Proof. destruct (Nat.eq_dec z 1) as [E|E];[|clear - Z1 E;lia]. exfalso. rewrite Kz,E in Rg. destruct Rg;discriminate. Qed.
Lemma k7c : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma c24 : 24<=C. Proof. pose proof (lin3x05_shape.root_big n z Kz) as B. clear - B. lia. Qed.
(* every row up to len is good, or one of them is in a gap *)
Theorem all_good len : len+4<=k -> (forall i,i<len -> Good k i) \/ GAP_miss k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ ROWGAP_date k.
Proof.
 pose proof k7c as K. pose proof c24 as C2. induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (fact_of k len K ltac:(lia) C2 H) as [A|[A|[A|[A|[A|(U13 & F)]]]]];
  [do 5 right;left;exists len;exact (conj J A)|right;left;exists len;exact (conj J A)|do 2 right;left;exists len;exact (conj J A)|do 3 right;left;exists len;exact (conj J A)|do 4 right;left;exists len;exact (conj J A)|].
 left. intros i I. destruct (Nat.eq_dec i len) as [->|Ne];[|apply G;lia]. exact (conj U13 (conj F (zero_low k len K ltac:(lia) C2 H))).
Qed.
Theorem none_up len : 2+len+4<=k -> (forall i,2<=i<2+len -> kindOf k i<>Carry) \/ GAP_carry_up k.
Proof.
 induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 destruct (kind_dec (kindOf k (2+len)) Carry) as [E|E];[right;exists (2+len);split;[lia|split;[lia|exact (proj1 (kind_carry _ _) E)]]|].
 left. intros i I. destruct (Nat.eq_dec i (2+len)) as [->|Ne];[exact E|exact (G i ltac:(lia))].
Qed.
Lemma top_dec : topDates k \/ ~topDates k.
Proof.
 unfold topDates,paid. destruct (Nat.eq_dec (rU k (k-7) mod 4) 2);[|right;tauto]. destruct (Nat.eq_dec (rU k (k-6) mod 4) 3);[|right;tauto]. destruct (Nat.eq_dec (rU k (k-5) mod 4) 1);[|right;tauto].
 destruct (Nat.eq_dec (rU k (k-5)) (rM k (k-5)));[|right;tauto]. destruct (Nat.eq_dec (rU k (k-7)) (rM k (k-7)));[left;tauto|]. destruct (Z_le_gt_dec (rowToll k (k-7)) (price k (k-7)));[left;tauto|right;intros (_ & _ & _ & [H|(_ & H)] & _);[contradiction|lia]].
Qed.
(* what holds off the gaps *)
Definition Clean : Prop := (forall i,i<3+z -> Good k i) /\ (forall i,2<=i<3+z -> kindOf k i<>Carry) /\ (forall j,j<=1 -> kindOf k j=Carry -> kindOf k (S j)=Paid /\ ~gone_tall k (S j)) /\
 kindOf k 0<>Tie /\ topDates k.
Theorem clean_or : Clean \/ ROWGAP k.
Proof.
 pose proof k7c as K. destruct (all_good (3+z) ltac:(lia)) as [G|G];[|right;unfold ROWGAP;tauto]. destruct (none_up (S z) ltac:(lia)) as [N|N];[|right;unfold ROWGAP;tauto].
 destruct (Nat.eq_dec (rU k 0) (rM k 0)) as [T|T];[right;unfold ROWGAP,GAP_two_tie;tauto|].
 destruct top_dec as [D|D];[|right;unfold ROWGAP,ROWGAP_date;tauto].
 assert (One:forall j,j<=1 -> (kindOf k j=Carry -> kindOf k (S j)=Paid /\ ~gone_tall k (S j)) \/ ROWGAP k).
 { intros j J. destruct (kind_dec (kindOf k j) Carry) as [E|E];[|left;intro H;contradiction].
   destruct (kind_dec (kindOf k (S j)) Paid) as [P|P].
   - destruct (tall_dec k (S j)) as [Q|Q];[right|left;intros _;exact (conj P Q)]. unfold ROWGAP. do 7 right. left. exists j. split;[exact J|]. split;[exact (proj1 (kind_carry _ _) E)|]. split;[exact (proj1 (kind_paid _ _) P)|exact Q].
   - right. unfold ROWGAP. do 6 right. left. exists j. split;[exact J|]. split;[exact (proj1 (kind_carry _ _) E)|]. intro Q. exact (P (proj2 (kind_paid _ _) Q)). }
 destruct (One 0 ltac:(lia)) as [A0|A0];[|right;exact A0]. destruct (One 1 ltac:(lia)) as [A1|A1];[|right;exact A1].
 left. split;[exact G|]. split;[intros i I;apply N;lia|]. split;[intros [|[|j]] J;[exact A0|exact A1|lia]|]. split;[intro H;exact (T (proj1 (tie_kind _ _) H))|]. exact D.
Qed.
Local Notation rows := (rowsK k 0 (3+z)).
Lemma rows_two : rows=(Z.of_nat (rU k 0),kindOf k 0)::(Z.of_nat (rU k 1),kindOf k 1)::rowsK k 2 (S z). Proof. reflexivity. Qed.
Lemma none_list j len : (forall i,j<=i<j+len -> kindOf k i<>Carry) -> lin3xu8_pass.noCarry (rowsK k j len)=true.
Proof.
 revert j. induction len as [|len IH];intros j H;[reflexivity|]. rewrite rowsK_S. unfold lin3xu8_pass.noCarry. cbn [List.forallb snd]. apply andb_true_intro. split;[|apply IH;intros i I;apply H;lia].
 specialize (H j ltac:(lia)). destruct (kindOf k j);try reflexivity. exfalso. exact (H eq_refl).
Qed.
(* THE LINKS: any front, row two raised or not *)
Theorem clean_rows b f : Clean -> (b=true -> kindOf k 0=Paid /\ raisedOK k 0 /\ ~gone_tall k 0 /\ f<>lin3f27_link.FV) -> RowsOK n0 z f (rowsV k 0 b rows).
Proof.
 intros (G & N & A & T & (D0 & D1 & D2 & D3 & D4)) B. pose proof k7c as K.
 assert (Fs:Facts k 0 rows) by (apply facts_K;intros i I;apply G;lia).
 pose proof (links_of k K (3+z) 0 b f ltac:(lia) (fun i I=>G i ltac:(lia)) ltac:(intros i _ I E;destruct (Nat.le_gt_cases i 1) as [L|L];[exact (A i L E)|exfalso;exact (N i ltac:(lia) E)]) (fun E _=>B E)) as Lk.
 assert (Ln:length rows=3+z) by apply rowsK_len.
 assert (Lv:length (rowsV k 0 b rows)=3+z) by (rewrite rowsV_len;exact Ln).
 split;[exact Lv|]. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (lin3xu0_level.rowsV_grow k rows K 0 b Fs) as Gr. rewrite Ln in Gr.
   assert (Lc:lin3xu0_level.lowCarry rows=true) by (exact (none_list 2 (S z) ltac:(intros i I;apply N;lia))).
   assert (Co:16*lin3xu0_level.costs k 0 b rows<=dP (lin3e584_row.profile k (S z))).
   { pose proof (lin3xu0_level.costs_low n0 z Kz z2 b rows Lc) as C1. pose proof (lin3ya8_z_xu0_level.sum_small n0 z Kz z2). lia. }
   lia.
 - exists 3. intros lo hi Lo Hi. change (Pnx (lin3e223_place.upperP k)) with (dP (rD k 0)) in Hi|-*. change (10+Z.of_nat 0)%Z with 10%Z in Lk.
   pose proof (lin3ya8_z_xt0_tall.links_ok _ _ _ _ _ lo hi Lk) as Ok. rewrite Lv in Ok. change (dP (rD k 0)) with (Pnx (lin3e223_place.upperP k)) in Ok at 1.
   rewrite (lin3i48_shape.scale_top k z) in Ok. specialize (Ok ltac:(clear - Lo;lia) ltac:(clear - Hi;lia)).
   rewrite lin3xt0_rows.last_map in Ok. replace (List.last (rowsFr f rows) f) with F1 in Ok;[exact Ok|]. symmetry.
   destruct (last_three k z 0 f f) as (g & E). replace (3+z) with (z+3) by lia. rewrite E. rewrite !Nat.add_0_l.
   replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
   rewrite (proj2 (tie_kind k (S (S z))) D4). destruct (G z ltac:(lia)) as (Ua & _). destruct (G (S z) ltac:(lia)) as (Ub & Fb & _). destruct (G (S (S z)) ltac:(lia)) as (Uc & _).
   assert (S0:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k z))=1) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k z) 4);pose proof (Z.div_mod (Z.of_nat (rU k z)-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k z)-9) 4 ltac:(lia));lia).
   assert (S1:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S z)))=2) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));lia).
   assert (S2:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S (S z))))=0) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S (S z))) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));lia).
   assert (Fa:nextS g (Z.of_nat (rU k z)) (kindOf k z)<>F1).
   { destruct D3 as [E3|E3];[rewrite (proj2 (tie_kind k z) E3)|rewrite (proj2 (kind_paid k z) E3)];cbn [nextS];rewrite S0;[destruct g|];discriminate. }
   assert (Fb1:forall h,h<>F1 -> nextS h (Z.of_nat (rU k (S z))) (kindOf k (S z))=F1).
   { intros h H. pose proof (Nat.div_mod_eq (rU k (S z)) 4) as Dv. destruct (kindOf k (S z));cbn [nextS];rewrite ?S1;try reflexivity.
     - destruct h;try reflexivity. exfalso. exact (H eq_refl).
     - unfold lin3xe2_num.oddFront. assert (M3:(Z.of_nat (rU k (S z)) mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,D1;reflexivity). rewrite M3. reflexivity.
     - destruct Fb as (_ & M4 & _). lia. }
   rewrite (Fb1 _ Fa). cbn [nextS]. rewrite S2. reflexivity.
Qed.
(* ROWS THREE AND UP walk to row two, row two not Carry *)
Theorem clean_pass : Clean -> kindOf k 0<>Carry -> lin3ya8_z_xu8_entry.Pass n0 z (rowsV k 1 false (rowsK k 1 (2+z))).
Proof.
 intros (G & N & A & _) _. assert (F:Facts k 1 (rowsK k 1 (2+z))) by (apply facts_K;intros i I;apply G;lia).
 change (rowsK k 1 (2+z)) with ((Z.of_nat (rU k 1),kindOf k 1)::rowsK k 2 (S z)) in F|-*.
 destruct (kind_dec (kindOf k 1) Carry) as [E|E].
 - destruct (A 1 (le_n _) E) as (P & _). change (rowsK k 2 (S z)) with ((Z.of_nat (rU k 2),kindOf k 2)::rowsK k 3 z) in F|-*. rewrite E in F|-*.
   apply lin3ya8_z_xu8_entry.pass_carry;[exact Kz|apply rowsK_len|apply none_list;intros i I;apply N;lia|rewrite P;reflexivity|exact F].
 - apply lin3ya8_z_xu8_entry.pass_plain;[exact Kz|exact Z1|apply rowsK_len|apply none_list;intros i I;apply N;lia|exact E|exact F].
Qed.
Theorem clean_entry : Clean -> EntryB n0 z (rowsV k 0 false rows).
Proof.
 intro Cl. pose proof Cl as (G & N & A & T & _). assert (F:Facts k 0 rows) by (apply facts_K;intros i I;apply G;lia).
 destruct (kind_dec (kindOf k 0) Carry) as [E|E].
 - destruct (A 0 ltac:(lia) E) as (P & _). rewrite rows_two in F|-*. rewrite E,P in F|-*.
   apply (lin3xv6_entry.entry_carry n0 z Kz Z1);[apply rowsK_len|apply none_list;intros i I;apply N;lia|exact F].
 - pose proof (clean_pass Cl E) as Pa. replace (rowsV k 0 false rows) with (rowV k 0 false (kindOf k 0)::rowsV k 1 false (rowsK k 1 (2+z))) by (change rows with ((Z.of_nat (rU k 0),kindOf k 0)::rowsK k 1 (2+z));cbn [rowsV];destruct (kindOf k 0);try reflexivity;exfalso;exact (E eq_refl)).
   apply (lin3xv6_entry.entry_pass n0 z Kz Z1);[exact Pa|]. exact (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) T E (proj1 F)).
Qed.
Theorem rows_cover : (exists ws,EntryB n0 z ws /\ forall f,RowsOK n0 z f ws) \/ ROWGAP k.
Proof.
 destruct clean_or as [Cl|G];[left|right;exact G]. exists (rowsV k 0 false rows). split;[exact (clean_entry Cl)|]. intro f. apply (clean_rows false f Cl). discriminate.
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: row two paid, its deadline raised by one *)
Definition COUPLED_K3 (k:nat) : Prop := ~paid k 0.
Definition GAP_again_tall (k:nat) : Prop := gone_tall k 0.
Theorem rows_cover_again : C mod 4=3 -> (lin3x05_guard.contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists ws ws1,lin3ya6_parts.EntryAgain n0 z ws ws1 /\ RowsOK n0 z FE ws1) \/ ROWGAP k \/ COUPLED_K3 k \/ GAP_again_tall k.
Proof.
 intros M X. pose proof k7c as K. pose proof c24 as C2. destruct clean_or as [Cl|G];[|right;left;exact G].
 destruct (kind_dec (kindOf k 0) Paid) as [P|P];[|do 2 right;left;intro Q;exact (P (proj2 (kind_paid _ _) Q))].
 destruct (tall_dec k 0) as [Q|Q];[do 3 right;exact Q|]. left.
 assert (Rs:raisedOK k 0).
 { pose proof (lin3exv_dates.extra_root k _ _ K (lin3w11_rows.row_second k K) M ltac:(lia)) as Lk. unfold raisedOK. cbv zeta.
   refine (lin3exv_edge.extra_total k 0 _ _ _ _ K (lin3xu0_row.row_is k 0 K ltac:(lia)) _ Lk _);[|exact X].
   change (rM k 0) with (S (finalK k)). unfold lin3e668_law.finalCall. assert (1<=(C-12)/4) by (apply Nat.div_le_lower_bound;lia). lia. }
 pose proof (clean_pass Cl ltac:(rewrite P;discriminate)) as Pa.
 assert (F0:Fact k 0 Paid) by (pose proof (proj1 (proj2 (proj1 Cl 0 ltac:(lia)))) as F;rewrite P in F;exact F).
 exists (rowV k 0 false Paid::rowsV k 1 false (rowsK k 1 (2+z))),(rowV k 0 true Paid::rowsV k 1 false (rowsK k 1 (2+z))). split.
 - apply (lin3xv6_entry.entry_again n0 z Kz Z1);[exact M|exact (proj2 (lin3xu0_arr.head_paid n0 F0))|exact Pa|exact (lin3xu0_arr.head_law n0 z Kz Z1 Paid ltac:(discriminate) ltac:(discriminate) F0)|
     exact (lin3xu0_arr.head_occ n0 z Kz Z1 Paid ltac:(lia) M eq_refl F0)].
 - assert (Nv:FE<>lin3f27_link.FV) by discriminate. pose proof (clean_rows true FE Cl (fun _=>conj P (conj Rs (conj Q Nv)))) as R.
   assert (El:rowsV k 0 true rows=rowV k 0 true Paid::rowsV k 1 false (rowsK k 1 (2+z))) by (change (3+z) with (S (2+z));rewrite rowsK_S,P;reflexivity).
   rewrite El in R. exact R.
Qed.
End Cover.
