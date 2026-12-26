(* lin3ya4_clear, by hand (stage lin3ya4): A GAP OF THE CHILD COVER IS A STATEMENT THAT CAN BE FALSE.
   row_paid_cut : a row cut by lin3w48's cutT at its own date pays its toll.
   clear_rows   : a table of the common checker (lin3y03_level.commonT) with rows of kind Paid or Tight, five dates between row two and its deadline, and the residues 2, 3, 1 at the last three rows:
                  no gap of the rows and no gap of row two (KIDROWS and KIDTWO are false).
   clear_four   : with stop Four, root First and an even root date, all of KIDGAP2 is false at the level.
   Level a variable.  A gap that is false says that the cover gives the step there; it is not a statement that the machine never halts. *)
From L3 Require lin3xu0_row lin3xv6_kind lin3xv6_cover lin3xw1_cover lin3xs7_true lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_c_w24_two lin3w11_rows lin3exv_dates lin3e786_switch lin3e787_stop lin3f01_guard lin3xs8_band lin3xv1_kid lin3xv1_cover lin3xv1_kidm lin3xv2_cover lin3ya4_cover2 lin3e668_law lin3e671_law lin3e83_law lin3e565_tail lin3e41_tow lin3e9_unit lin3e227_upper lin3e699_guard lin3e699_pin.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3w48_fast lin3y03_num lin3y03_level.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation price := lin3xv6_kind.price.
Local Notation rowToll := lin3xv6_kind.rowToll.
Local Notation cutT := lin3w48_c_w12_level.cutT.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation aboveT := lin3w48_c_w12_level.aboveT.
Local Notation markZ := lin3w48_c_w12_level.markZ.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e671_law.rootDate lin3e570_row.rowPrice.
Lemma row_paid_cut k j U M X : 7<=k -> j+5<=k -> pK k=X -> Z.of_nat (rU k j)=U -> cutT k j U M X=true -> (rowToll k j<=price k j)%Z.
Proof.
 intros K J EX EU T. pose proof (lin3w48_c_w12_level.cutT_low _ _ _ _ _ T) as Lo.
 assert (Lt:(U<M)%Z). { unfold lin3w48_c_w12_level.cutT in T. repeat rewrite Bool.andb_true_iff in T. destruct T as (_ & T). apply Z.ltb_lt in T. exact T. }
 destruct (lin3w48_c_w12_level.cut_facts k j (rU k j) (Z.to_nat M) U M X K EX EU ltac:(clear -Lo Lt;lia) T) as (h & Eh & _ & H & _).
 unfold lin3xv6_kind.rowToll,lin3xv6_kind.price. apply (lin3w11_rows.row_paid k j _ _ _ K (lin3xu0_row.row_is k j K ltac:(clear -J;lia))). rewrite Eh. exact H.
Qed.
(* a row that is tied or paid, and not low *)
Definition fine (k j:nat) : Prop := (rU k j=rM k j \/ (rowToll k j<=price k j)%Z) /\ 13<=rU k j /\ (rU k j=rM k j \/ 2*(16*k+80)<=rU k j).
Lemma fine_gone k j : 7<=k -> j+5<=k -> fine k j -> ~lin3xv6_kind.row_miss k j /\ ~lin3xv6_kind.row_edge k j /\ ~lin3xv6_kind.row_high2 k j /\ ~lin3xv6_kind.row_high0 k j /\ ~lin3xv6_cover.carries k j /\ ~lin3xv6_kind.row_low k j.
Proof.
 intros K J (P & L13 & Lo).
 assert (Tl:(lin3e9_unit.AP (lin3e41_tow.dP (rD k j))<rowToll k j)%Z).
 { unfold lin3xv6_kind.rowToll. rewrite (lin3xu0_row.row_size k j K ltac:(clear -J;lia)). exact (lin3exv_dates.toll_ratio' k j K). }
 unfold lin3xv6_kind.row_miss,lin3xv6_kind.row_edge,lin3xv6_kind.row_high2,lin3xv6_kind.row_high0,lin3xv6_cover.carries,lin3xv6_kind.row_low.
 generalize dependent (lin3e9_unit.AP (lin3e41_tow.dP (rD k j))). intros a Tl. repeat split;intro H;clear -P L13 Lo Tl H;lia.
Qed.
(* the residues of the last three rows, the size of every date, row two away from its deadline: read off the table *)
Definition endsT (z:nat) (r:RegLevel) : bool := let us:=above z r in let v:=fun i=>nth i us 0%Z in
 Nat.leb 3 z &&& (v (z-3)%nat mod 4=?2)%Z &&& (v (z-2)%nat mod 4=?3)%Z &&& (v (z-1)%nat mod 4=?1)%Z &&& (v (z-1)%nat=?(v (z-2)%nat-9)/4)%Z &&& forallb (fun U=>(13<=?U)%Z) us &&& (row 0 r+5<=?callZ r+1)%Z &&& (2*(16*Z.of_nat (z+7)+80)<=?row 0 r)%Z.
Section Rows.
Variables (n0 z:nat) (r:RegLevel).
Local Notation k := (level (S n0)).
Hypothesis T : commonT n0 z r=true.
Hypothesis W : gW r=Paid \/ gW r=Tight.
Hypothesis En : endsT z r=true.
(* one form for the two kinds of row two *)
Lemma rows_same : (rowToll k 0<=price k 0)%Z /\ cutT k 1 (row 1 r) ((row 0 r-9)/4)%Z (scaleT k)=true /\ bigT k (row 1 r)=true /\
 cutT k 2 (row 2 r) ((row 1 r-9)/4)%Z (scaleT k)=true /\ bigT k (row 2 r)=true /\ forall i,i<z -> aboveT k (scaleT k) (row 2 r) (above z r) i=true.
Proof.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & _ & P & _ & _ & EX & EF & Rw & _). assert (K:7<=k) by (clear - Kz;lia). unfold rowsP in Rw.
 assert (S2:forall U,lin3e786_switch.secondToll k=U -> U=true -> (rowToll k 0<=price k 0)%Z) by (intros U <- H;apply Z.leb_le;exact H).
 destruct W as [E|E];rewrite E in Rw.
 - destruct (lin3w48_c_w12_level.row2 _ _ _ _ _ _ _ _ K Kz EX EF Rw) as (_ & S & _). destruct (lin3w48_c_w12_level.parts _ _ _ _ _ _ _ _ K Kz Rw) as (_ & _ & A & B & C & D & F & _).
   split;[exact (S2 _ eq_refl S)|]. repeat (split;[assumption|]). exact F.
 - destruct Rw as (R1 & R2 & _). destruct (lin3w48_c_w24_two.paid_facts _ _ _ _ K EX EF R1) as (V & S & _). pose proof (lin3w48_c_w17_rest.parts _ _ _ _ _ _ _ K Kz R2) as Pt. destruct Pt as (_ & A & B & C & D & F & _).
   split;[exact (S2 _ eq_refl S)|]. repeat (split;[assumption|]). exact F.
Qed.
Lemma ends_parts : let us:=above z r in let v:=fun i=>nth i us 0%Z in
 (3<=z)%nat /\ (v (z-3)%nat mod 4=2 /\ v (z-2)%nat mod 4=3 /\ v (z-1)%nat mod 4=1 /\ v (z-1)%nat=(v (z-2)%nat-9)/4 /\ (forall i,(i<length us)%nat -> 13<=v i) /\ row 0 r+5<=callZ r+1 /\ 2*(16*Z.of_nat (z+7)+80)<=row 0 r)%Z.
Proof.
 intros us v. pose proof En as H. unfold endsT in H. cbv zeta in H. fold us in H. apply both in H. destruct H as (H & I). apply both in H. destruct H as (H & G). apply both in H. destruct H as (H & F). apply both in H. destruct H as (H & E). apply both in H. destruct H as (H & D). apply both in H. destruct H as (H & C). apply both in H. destruct H as (A & B).
 apply Nat.leb_le in A. apply Z.eqb_eq in B,C,D,E. apply Z.leb_le in G,I. rewrite forallb_forall in F.
 repeat (split;[assumption|]). split;[|split;assumption]. intros i Hi. apply Z.leb_le. apply F. apply nth_In. exact Hi.
Qed.
Lemma nth_dates j : j+5<=k -> 3<=j -> Z.of_nat (rU k j)=nth (j-3) (above z r) 0%Z /\ 9<=rU k j.
Proof.
 intros J J3. destruct (reg_parts n0 z r T) as ((Kz & _) & _). destruct (lin3xs7_true.own_rows n0 z r T) as (_ & _ & _ & H).
 destruct (H (j-3) ltac:(clear -Kz J J3;lia)) as (A & B). replace (3+(j-3)) with j in A,B by (clear -J3;lia). split;[symmetry;exact A|exact B].
Qed.
Lemma above_short i : ~i<length (above z r) -> nth i (above z r) 0%Z=0%Z. Proof. intro H. apply nth_overflow. lia. Qed.
Theorem all_fine j : j+5<=k -> fine k j.
Proof.
 intro J. destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & _ & P & _ & _ & EX & EF & _ & _). assert (K:7<=k) by (clear - Kz;lia).
 destruct (lin3xs7_true.own_rows n0 z r T) as (O0 & O1 & O2 & _). destruct rows_same as (P0 & C1 & B1 & C2 & B2 & Ab). destruct ends_parts as (_ & _ & _ & _ & _ & L13 & _ & B0).
 change (lin3xs7_true.rowN k 0) with (rU k 0) in O0. change (lin3xs7_true.rowN k 1) with (rU k 1) in O1. change (lin3xs7_true.rowN k 2) with (rU k 2) in O2.
 assert (Bg:forall U u,Z.of_nat u=U -> bigT k U=true -> 13<=u /\ 2*(16*k+80)<=u).
 { intros U u E B. unfold lin3w48_c_w12_level.bigT in B. apply Z.leb_le in B. clear -E B. lia. }
 unfold fine. destruct j as [|[|[|i]]].
 - split;[right;exact P0|]. clear -O0 B0 Kz. lia.
 - destruct (Bg _ _ (eq_sym O1) B1) as (X1 & X2). split;[right;exact (row_paid_cut k 1 _ _ _ K J EX (eq_sym O1) C1)|]. split;[exact X1|right;exact X2].
 - destruct (Bg _ _ (eq_sym O2) B2) as (X1 & X2). split;[right;exact (row_paid_cut k 2 _ _ _ K J EX (eq_sym O2) C2)|]. split;[exact X1|right;exact X2].
 - destruct (nth_dates (S (S (S i))) J ltac:(lia)) as (V & N9). replace (S (S (S i))-3) with i in V by lia.
   assert (Hi:i<z) by (clear -Kz J;lia). specialize (Ab i Hi). unfold lin3w48_c_w12_level.aboveT in Ab. cbv zeta in Ab. rewrite <-V in Ab. apply Bool.andb_true_iff in Ab. destruct Ab as (_ & Ab).
   assert (Mk:Z.of_nat (rM k (S (S (S i))))=markZ (row 2 r) (above z r) i).
   { change (rM k (S (S (S i)))) with (lin3e565_tail.thirdLength (rU k (S (S i)))). destruct i as [|i].
     - cbn [lin3w48_c_w12_level.markZ]. apply lin3w48_c_w12_level.length_at;[exact (eq_sym O2)|]. destruct (Bg _ _ (eq_sym O2) B2) as (X1 & _). clear -X1. lia.
     - cbn [lin3w48_c_w12_level.markZ]. destruct (nth_dates (S (S (S i))) ltac:(clear -J;lia) ltac:(lia)) as (V' & N'). replace (S (S (S i))-3) with i in V' by lia.
       exact (lin3w48_c_w12_level.length_at _ _ V' N'). }
   assert (G13:13<=rU k (S (S (S i)))).
   { destruct (le_lt_dec (length (above z r)) i) as [Sh|Lg];[rewrite (above_short i ltac:(clear -Sh;lia)) in V;clear -V N9;lia|]. pose proof (L13 i Lg) as H. clear -H V. lia. }
   destruct (Z.of_nat (rU k (S (S (S i))))<?markZ (row 2 r) (above z r) i)%Z.
   + apply Bool.andb_true_iff in Ab. destruct Ab as (Ct & B). destruct (Bg _ _ eq_refl B) as (_ & X2).
     split;[right;exact (row_paid_cut k _ _ _ _ K J EX eq_refl Ct)|]. split;[exact G13|right;exact X2].
   + apply Bool.andb_true_iff in Ab. destruct Ab as (Q & _). apply Z.eqb_eq in Q. assert (E:rU k (S (S (S i)))=rM k (S (S (S i)))) by (clear -Q Mk;lia).
     split;[left;exact E|]. split;[exact G13|left;exact E].
Qed.
Theorem top_dates_here : lin3xv6_cover.topDates k.
Proof.
 destruct (reg_parts n0 z r T) as ((Kz & _) & _). destruct ends_parts as (Z3 & R1 & R2 & R3 & Tie & _). unfold lin3xv6_cover.topDates.
 replace (k-7) with z by (clear -Kz;lia). replace (k-6) with (S z) by (clear -Kz;lia). replace (k-5) with (S (S z)) by (clear -Kz;lia).
 destruct (nth_dates z ltac:(clear -Kz;lia) Z3) as (V1 & _). destruct (nth_dates (S z) ltac:(clear -Kz;lia) ltac:(clear -Z3;lia)) as (V2 & N2). destruct (nth_dates (S (S z)) ltac:(clear -Kz;lia) ltac:(clear -Z3;lia)) as (V3 & _).
 replace (S z-3) with (z-2) in V2 by (clear -Z3;lia). replace (S (S z)-3) with (z-1) in V3 by (clear -Z3;lia).
 rewrite <-V1 in R1. rewrite <-V2 in R2,Tie. rewrite <-V3 in R3,Tie.
 assert (Md:forall u c,(Z.of_nat u mod 4=Z.of_nat c)%Z -> u mod 4=c) by (intros u c H;apply Nat2Z.inj;rewrite Nat2Z.inj_mod;exact H).
 split;[exact (Md _ 2 R1)|]. split;[exact (Md _ 3 R2)|]. split;[exact (Md _ 1 R3)|]. split.
 - destruct (all_fine z ltac:(clear -Kz;lia)) as ([E|P] & _);[left;exact E|]. destruct (Nat.eq_dec (rU k z) (rM k z)) as [E|E];[left;exact E|right;exact (conj E P)].
 - change (rM k (S (S z))) with (lin3e565_tail.thirdLength (rU k (S z))). pose proof (lin3w48_c_w12_level.length_at (rU k (S z)) _ eq_refl N2) as L. clear -L Tie. lia.
Qed.
Theorem clear_rows : ~lin3xw1_cover.KIDROWS k /\ ~lin3xw1_cover.KIDTWO k.
Proof.
 destruct (reg_parts n0 z r T) as ((Kz & _) & _ & _ & _ & _ & _ & EF & _). assert (K:7<=k) by (clear - Kz;lia).
 assert (Fg:forall j,j+5<=k -> _) by (intros j J;exact (fine_gone k j K J (all_fine j J))).
 destruct (lin3xs7_true.own_rows n0 z r T) as (O0 & _). change (lin3xs7_true.rowN k 0) with (rU k 0) in O0. destruct ends_parts as (_ & _ & _ & _ & _ & _ & Far & _).
 assert (Far':rU k 0+5<=rM k 0) by (change (rM k 0) with (S (finalK k));clear -O0 Far EF;lia). split.
 - unfold lin3xw1_cover.KIDROWS. intros [(j & J & H)|[(j & J & H)|[(j & J & H)|[(j & J & H)|[H|[(j & _ & J & H)|[(j & J & H)|H]]]]]]];try (destruct (Fg j J) as (F1 & F2 & F3 & F4 & F5 & F6);tauto).
   + destruct (all_fine 1 ltac:(clear -Kz;lia)) as (P & _). destruct H as (H1 & H2 & _). destruct P as [P|P];[exact (H1 P)|clear -H2 P;lia].
   + exact (H top_dates_here).
 - unfold lin3xw1_cover.KIDTWO. intros [H|H].
   + destruct (Fg 0 ltac:(clear -K;lia)) as (_ & _ & _ & _ & F & _). exact (F H).
   + unfold lin3xw1_cover.KID_two_near in H. clear -H Far'. lia.
Qed.
End Rows.
(* THE WHOLE LIST at a level with stop Four, root First, even root date *)
Theorem clear_four n0 z r : let k:=level (S n0) in commonT n0 z r=true -> gW r=Paid \/ gW r=Tight -> endsT z r=true -> gS r=Four -> gR r=First -> (gC r mod 2=0)%Z -> ~lin3ya4_cover2.KIDGAP2 k.
Proof.
 intros k T W En St Ro Ev. destruct (clear_rows n0 z r T W En) as (NR & N2). destruct (reg_parts n0 z r T) as ((Kz & _) & (Cv & _) & _ & SP & RP & _). fold k in NR,N2,Kz,Cv,SP,RP.
 rewrite St in SP. rewrite Ro in RP. destruct SP as (Ch & Ta). unfold rootP in RP. cbv zeta in RP. rewrite <-Cv in Ev.
  unfold lin3ya4_cover2.KIDGAP2. intros [G|[G|[G|G]]];[|exact (NR G)|exact (N2 G)|].
 - unfold lin3e787_stop.chooseStop in Ch. cbv zeta in Ch. unfold lin3f01_guard.tailArith in Ta. cbv zeta in Ta.
   assert (Py:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;[reflexivity|unfold k;rewrite scale_ok;apply scale_nn]).
   destruct (Z.leb_spec (2^pK k) (5*lin3e699_pin.measured k (lin3e699_guard.lastTurn k))) as [|E1];[discriminate|].
   destruct (Z.leb_spec (2^pK k) (5*1021*lin3e699_pin.measured k (lin3e699_guard.lastTurn k))) as [|E2];[discriminate|].
   destruct (Z.leb_spec (2^pK k) (160*1021*lin3e699_pin.measured k (lin3e699_guard.lastTurn k))) as [|E3];[discriminate|].
   destruct (Z.leb_spec (2^pK k) (5*256*1021*lin3e699_pin.measured k (lin3e699_guard.lastTurn k))) as [|E4];[discriminate|].
   destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*lin3e699_pin.measured k (lin3e699_guard.lastTurn k))) as [E5|];[|discriminate].
   unfold lin3ya4_cover2.KIDSTOP2,lin3xv1_kid.KID_two,lin3xv1_cover.GAP_four,lin3xv1_kid.KID_merge_four,lin3xv1_kidm.KID_toll,lin3xs8_band.fullFour in G. cbv zeta in G. clear -G Ta E4 E5 Py. lia.
 - assert (Me:forall c,lin3e671_law.rootDate k mod 4=c -> (c=1 \/ c=3) -> False).
   { intros c M Hc. pose proof (f_equal Z.of_nat M) as M'. rewrite Nat2Z.inj_mod in M'. change (Z.of_nat 4) with 4%Z in M'. pose proof (Z.div_mod (Z.of_nat (lin3e671_law.rootDate k)) 4 ltac:(lia)) as D. pose proof (Z.div_mod (Z.of_nat (lin3e671_law.rootDate k)) 2 ltac:(lia)) as D2. rewrite Ev in D2. rewrite M' in D. clear -D D2 Hc. lia. }
   unfold lin3ya4_cover2.KIDROOT2,lin3xw1_cover.KID_mid_one,lin3xv2_cover.GAP_mid_one,lin3xw1_cover.KID_occ_one,lin3xw1_cover.KID_occ_three,lin3xw1_cover.KID_miss in G.
   destruct G as [(M & _)|[(M & _)|[(M & _)|(NF & _)]]];[exact (Me 1 M (or_introl eq_refl))|exact (Me 1 M (or_introl eq_refl))|exact (Me 3 M (or_intror eq_refl))|exact (NF RP)].
Qed.
