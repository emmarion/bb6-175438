(* lin3yb1_date (stage lin3yb1, by hand): THE LINE'S ROW DATES AS NUMBERS, k = level n, m = the root's last call.
   The line's rows are NOT the decks rD, rR of pinch and fold (lin3xu0_row): their masses are massR k i / 16336 (lin3x12_line.line_two, line_three, line_mass), so their dates are other numbers.
   Table index i: 0 = row two, S j = row j+3.  lX k i u a = the value of row i at date u, marker a (lin3yb1_kind.value_is: the row's own valueAt), a number with no tape in it.
   lU k m i = the first date at which the price passes the ceiling, or the deadline lM k m i;  lM 0 = S m, lM (S i) = thirdLength (lU i)  (as lin3xu0_row, with S m for S (finalCall)).
   NatLowL, NatUpL: lin3xw3_top's NatLow, NatUp for these rows; low_line, tops_line: its low_all, top_values.
   cut_index: the last listed row c; every row above it is tied, unless a row is cut at a low date (GAP_low_cut). *)
From L3 Require lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e27_geo lin3e304_many lin3e555_order lin3e565_seed lin3e565_tail lin3e653_find lin3w11_mass lin3xw3_top lin3ex6u_y01h_rows lin3ex6u_y01h_orbit.
From Coq Require Import Arith ZArith Lia Bool.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation massR := lin3w11_mass.massR.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation Lk := lin3xw3_top.Lk.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3w11_mass.massR Z.pow.

Definition lSz (k i:nat) : nat := PL k (S (S i)).
Definition lG (k i u a:nat) : Z := (gainAt (lamT (S i)) u a*massR k i)%Z.
Definition lX (k i u a:nat) : Z := ((lG k i u a/16336-kapT k (S i))/(lamT (S i)-1))%Z.
Definition lP (k i u:nat) : Z := lX k i u (u/2).
Definition lCeil (k i:nat) : Z := ((4^Z.of_nat (lSz k i)-(12*Z.of_nat (lSz k i)+16))/4)%Z.
Definition lOk (k i u:nat) : bool := (lP k i u<=?lCeil k i)%Z.
Fixpoint lU (k m i:nat) : nat := match i with 0 => lin3e653_find.boundary_at (lOk k 0) (S m) | S j => lin3e653_find.boundary_at (lOk k (S j)) (thirdLength (lU k m j)) end.
Definition lM (k m i:nat) : nat := match i with 0 => S m | S j => thirdLength (lU k m j) end.
Lemma lU_is k m i : lU k m i=lin3e653_find.boundary_at (lOk k i) (lM k m i). Proof. destruct i as [|i];reflexivity. Qed.

(* order between lX and the masses: no divisibility is needed *)
Theorem x_lt k i u a v : (lX k i u a<v <-> lG k i u a<16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) v)%Z.
Proof.
 pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20)%Z with 1048576%Z in L. unfold lX,lin3e27_geo.vL.
 generalize dependent (lamT (S i)). intros l L. generalize (lG k i u a) (kapT k (S i)). intros g kp.
 pose proof (Z.div_mod g 16336 ltac:(lia)) as E. pose proof (Z.mod_pos_bound g 16336 ltac:(lia)) as F. set (y:=(g/16336)%Z) in *.
 pose proof (Z.div_mod (y-kp) (l-1) ltac:(lia)) as E1. pose proof (Z.mod_pos_bound (y-kp) (l-1) ltac:(lia)) as F1. set (x:=((y-kp)/(l-1))%Z) in *. clearbody x y.
 split;intro H.
 - assert (A:((l-1)*(x+1)<=(l-1)*v)%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
 - destruct (Z_lt_ge_dec x v) as [G|G];[exact G|exfalso]. assert (A:((l-1)*v<=(l-1)*x)%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem ok_mass k i u : lOk k i u=true <-> (lG k i u (u/2)<16336*threshold k (S i))%Z.
Proof.
 unfold lOk,lP. rewrite Z.leb_le. rewrite <-Z.lt_succ_r. rewrite x_lt. unfold threshold. cbv zeta. unfold lCeil,lSz,Z.succ. reflexivity.
Qed.
Theorem date_line k m i : lU k m i<=lM k m i /\ (lU k m i=lM k m i \/ (lCeil k i<lP k i (lU k m i))%Z) /\ forall u,u<lU k m i -> lOk k i u=true.
Proof.
 rewrite lU_is. destruct (lin3e653_find.boundary_spec (lOk k i) (lM k m i)) as (A & B & C). split;[exact A|]. split;[|exact C].
 destruct B as [B|B];[left;exact B|right]. unfold lOk in B at 1. apply Z.leb_gt in B. exact B.
Qed.

Lemma Lthree_big e : 838<=lin3xw3_top.Lthree e. Proof. induction e as [|e IH];cbn [lin3xw3_top.Lthree];lia. Qed.
Fixpoint Fl (e:nat) : nat := match e with 0 => 49 | S f => 4*Fl f+9 end.
Lemma Fl_low e : 49<=Fl e. Proof. induction e as [|e IH];cbn [Fl];lia. Qed.
Lemma Fl_third e : thirdLength (Fl (S e))=Fl e.
Proof. unfold lin3e565_tail.thirdLength. cbn [Fl]. replace (4*Fl e+9-9) with (Fl e*4) by lia. apply Nat.div_mul. discriminate. Qed.
Lemma Fl_room e : 2<=e -> 8*(e+7)+400<=Fl e.
Proof. intro E. induction E as [|e E IH];[cbn;lia|]. cbn [Fl]. lia. Qed.
Section Top.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Definition NatLowL : Prop := Lk (k-5)<=S m /\ forall j,j+5<=k -> forall h,h<Lk (k-5-j) -> lOk k j h=true.
Definition NatUpL : Prop := exists h,h<=3364 /\ lOk k (k-8) h=false.
Definition GAP_low_cut : Prop := exists j,j+5<=k /\ U j<D j /\ U j<32*k+1609.
Lemma date_ge i L : L<=D i -> (forall h,h<L -> lOk k i h=true) -> L<=U i.
Proof.
 intros A H. destruct (date_line k m i) as (_ & E & _). destruct (le_lt_dec L (U i)) as [G|G];[exact G|exfalso].
 destruct E as [E|E];[lia|]. specialize (H _ G). unfold lOk in H. apply Z.leb_le in H. lia.
Qed.
Lemma date_most i h : lOk k i h=false -> U i<=h.
Proof.
 intro H. destruct (date_line k m i) as (_ & _ & B). destruct (le_lt_dec (U i) h) as [G|G];[exact G|exfalso]. rewrite (B h G) in H. discriminate H.
Qed.
Lemma date_dead i : U i<=D i. Proof. exact (proj1 (date_line k m i)). Qed.
Lemma dead_S i : D (S i)=thirdLength (U i). Proof. reflexivity. Qed.
Theorem low_line : NatLowL -> forall i,i+5<=k -> Lk (k-5-i)<=U i.
Proof.
 intros (R0 & Lw) i. induction i as [|i IH];intro I.
 - rewrite Nat.sub_0_r. apply date_ge;[exact R0|]. intros h H. apply (Lw 0 I h). rewrite Nat.sub_0_r. exact H.
 - specialize (IH ltac:(lia)). apply date_ge;[|exact (Lw (S i) I)]. rewrite dead_S. replace (k-5-i) with (S (k-5-S i)) in IH by lia.
   rewrite <-lin3xw3_top.third_L. exact (lin3xw3_top.third_mono _ _ IH).
Qed.
Theorem tops_line : 8<=k -> NatLowL -> NatUpL ->
 U (k-7)=838 /\ D (k-7)=838 /\ U (k-6)=207 /\ D (k-6)=207 /\ U (k-5)=49 /\ D (k-5)=49.
Proof.
 intros K L (h & Hh & Hf). pose proof (low_line L) as Lo. pose proof (date_most _ _ Hf) as U8.
 pose proof (Lo (k-8) ltac:(lia)) as L8. replace (k-5-(k-8)) with 3 in L8 by lia. change (Lk 3) with 3361 in L8.
 pose proof (Lo (k-7) ltac:(lia)) as L7. replace (k-5-(k-7)) with 2 in L7 by lia. change (Lk 2) with 838 in L7.
 pose proof (Lo (k-6) ltac:(lia)) as L6. replace (k-5-(k-6)) with 1 in L6 by lia. change (Lk 1) with 207 in L6.
 pose proof (Lo (k-5) ltac:(lia)) as L5. replace (k-5-(k-5)) with 0 in L5 by lia. change (Lk 0) with 49 in L5.
 assert (M7:D (k-7)=838).
 { replace (k-7) with (S (k-8)) by lia. rewrite dead_S.
   pose proof (lin3xw3_top.third_mono _ _ L8) as A. pose proof (lin3xw3_top.third_mono (U (k-8)) 3364 ltac:(lia)) as B.
   assert (thirdLength 3361=838) by reflexivity. assert (thirdLength 3364=838) by reflexivity. lia. }
 pose proof (date_dead (k-7)) as D7. assert (E7:U (k-7)=838) by lia.
 assert (M6:D (k-6)=207) by (replace (k-6) with (S (k-7)) by lia;rewrite dead_S,E7;reflexivity).
 pose proof (date_dead (k-6)) as D6. assert (E6:U (k-6)=207) by lia.
 assert (M5:D (k-5)=49) by (replace (k-5) with (S (k-6)) by lia;rewrite dead_S,E6;reflexivity).
 pose proof (date_dead (k-5)) as D5. assert (E5:U (k-5)=49) by lia.
 repeat split;assumption.
Qed.
(* the top dates (lin3xv6_cover.topDates for the line's rows) *)
Definition topDatesL : Prop := U (k-7)=838 /\ D (k-7)=838 /\ U (k-6)=207 /\ D (k-6)=207 /\ U (k-5)=49 /\ D (k-5)=49.
Theorem top_of_nat : 8<=k -> NatLowL -> NatUpL -> topDatesL.
Proof. intros K L Up. exact (tops_line K L Up). Qed.
(* every date from the top date alone: a row's date is at most the deadline thirdLength of the date below it (as lin3xw3_low) *)
Theorem low_top : 49<=U (k-5) -> forall i,i+5<=k -> Fl (k-5-i)<=U i.
Proof.
 intro T. assert (G:forall e,e<=k-5 -> Fl e<=U (k-5-e)).
 { intro e. induction e as [|e IH];intro E.
   - rewrite Nat.sub_0_r. exact T.
   - specialize (IH ltac:(lia)). replace (k-5-e) with (S (k-5-S e)) in IH by lia. pose proof (date_dead (S (k-5-S e))) as B. rewrite dead_S in B.
     unfold lin3e565_tail.thirdLength in B. cbn [Fl]. pose proof (Fl_low e). pose proof (Nat.mul_div_le (U (k-5-S e)-9) 4). lia. }
 intros i I. replace i with (k-5-(k-5-i)) at 2 by lia. apply G. lia.
Qed.
End Top.

(* a date as index and slot *)
Definition sl (u:nat) : nat := (u-9) mod 4.
Lemma split_date u : 9<=u -> u=lin3e565_seed.thirdDate (thirdLength u)+sl u /\ sl u<=3.
Proof.
 intro H. unfold lin3e565_seed.thirdDate,thirdLength,sl. pose proof (Nat.div_mod_eq (u-9) 4). pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia.
Qed.
Lemma Lk_low d : 49<=Lk d. Proof. destruct d as [|[|e]];cbn [lin3xw3_top.Lk];[lia|lia|pose proof (Lthree_big e);lia]. Qed.
Lemma Lthree_room e : 8*(e+9)+400<=lin3xw3_top.Lthree e. Proof. induction e as [|e IH];cbn [lin3xw3_top.Lthree];lia. Qed.

(* THE NUMBERS lin3ya3_rows WANTS: M = k-6; h2x, q2, Hf, qf from the dates; c from the sizes *)
Section Shape.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Local Notation M := (k-6).
Definition h2 : nat := thirdLength (U 0).
Definition s2 : nat := sl (U 0).
Definition hf (j:nat) : nat := thirdLength (U (S j)).
Definition sf (j:nat) : nat := sl (U (S j)).
Hypothesis K : 9<=k.
Hypothesis Tp : topDatesL k m.
Lemma Lo_top : forall i,i+5<=k -> Fl (k-5-i)<=U i.
Proof. pose proof Tp as (_ & _ & _ & _ & T & _). apply low_top;lia. Qed.
Lemma low49 i : i+5<=k -> 49<=U i.
Proof. intro I. pose proof (Lo_top i I). pose proof (Fl_low (k-5-i)). lia. Qed.
Lemma two_date : dt2 h2 s2=U 0.
Proof. pose proof (low49 0 ltac:(lia)) as A. exact (eq_sym (proj1 (split_date (U 0) ltac:(lia)))). Qed.
Lemma row_date j : j<=M -> dt hf sf j=U (S j).
Proof. intro J. pose proof (low49 (S j) ltac:(lia)) as A. exact (eq_sym (proj1 (split_date (U (S j)) ltac:(lia)))). Qed.
Lemma row_dead j : Mf h2 hf j=D (S j). Proof. destruct j as [|j];reflexivity. Qed.
Lemma top_index : hf M=10.
Proof. unfold hf. replace (S M) with (k-5) by lia. destruct Tp as (_ & _ & _ & _ & E & _). rewrite E. reflexivity. Qed.
Lemma hf_two : 8*k+400<=h2 /\ 8*k+400<=hf 0.
Proof.
 pose proof (Fl_room (k-7) ltac:(lia)) as R. replace (k-7+7) with k in R by lia. split.
 - pose proof (Lo_top 0 ltac:(lia)) as A. pose proof (lin3xw3_top.third_mono _ _ A) as B. replace (k-5-0) with (S (S (k-7))) in B by lia. rewrite Fl_third in B. cbn [Fl] in B. unfold h2. lia.
 - pose proof (Lo_top 1 ltac:(lia)) as A. pose proof (lin3xw3_top.third_mono _ _ A) as B. replace (k-5-1) with (S (k-7)) in B by lia. rewrite Fl_third in B. unfold hf. lia.
Qed.
Lemma hf_down j : j<M -> hf (S j)<hf j.
Proof.
 intro J. unfold hf. pose proof (low49 (S j) ltac:(lia)) as A. pose proof (date_dead k m (S (S j))) as B. rewrite dead_S in B.
 pose proof (lin3xw3_top.third_mono _ _ B) as C. unfold lin3e565_tail.thirdLength in *. set (u:=U (S j)) in *. clearbody u.
 pose proof (Nat.div_mod_eq (u-9) 4). pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)).
 pose proof (Nat.div_mod_eq ((u-9)/4-9) 4). pose proof (Nat.mod_upper_bound ((u-9)/4-9) 4 ltac:(lia)). lia.
Qed.
Lemma last_big a : a<=M -> (exists c,c<=a /\ 8*k+400<=hf c /\ forall j,c<j<=a -> hf j<8*k+400).
Proof.
 induction a as [|a IH];intro A.
 - exists 0. split;[lia|]. split;[exact (proj2 hf_two)|]. intros. lia.
 - destruct (le_lt_dec (8*k+400) (hf (S a))) as [B|B].
   + exists (S a). split;[lia|]. split;[exact B|]. intros. lia.
   + destruct (IH ltac:(lia)) as (c & C1 & C2 & C3). exists c. split;[lia|]. split;[exact C2|]. intros j J.
     destruct (Nat.eq_dec j (S a)) as [->|N];[exact B|apply C3;lia].
Qed.
(* the index of the last listed row *)
Theorem cut_index : ~GAP_low_cut k m -> exists c,c<M /\ lin3ex6u_y01h_orbit.rowSizes k h2 s2 c hf sf /\ lin3ex6u_y01h_orbit.rowTies M c hf sf.
Proof.
 intro NG. destruct (last_big M (le_n _)) as (c & C1 & C2 & C3). pose proof top_index as T.
 assert (CM:c<M) by (destruct (Nat.eq_dec c M) as [E|E];[rewrite E,T in C2;lia|lia]).
 assert (Dn:forall a j,j+a<=M -> hf (j+a)<=hf j).
 { induction a as [|a IHa];intros j J;[rewrite Nat.add_0_r;apply le_n|]. pose proof (hf_down (j+a) ltac:(lia)). pose proof (IHa j ltac:(lia)). replace (j+S a) with (S (j+a)) by lia. lia. }
 assert (Tie:forall j,c<=j<M -> hf j=dt hf sf (S j)).
 { intros j J. rewrite (row_date (S j) ltac:(lia)). pose proof (date_dead k m (S (S j))) as L. change (hf j) with (D (S (S j))).
   destruct (Nat.eq_dec (U (S (S j))) (D (S (S j)))) as [E|E];[symmetry;exact E|exfalso]. apply NG. exists (S (S j)). split;[lia|]. split;[lia|].
   pose proof (C3 (S j) ltac:(lia)) as B. unfold hf in B. pose proof (split_date (U (S (S j))) ltac:(pose proof (low49 (S (S j)) ltac:(lia));lia)) as (E1 & E2). unfold lin3e565_seed.thirdDate in E1. lia. }
 exists c. split;[exact CM|]. split.
 - split;[exact (proj2 (split_date (U 0) ltac:(pose proof (low49 0 ltac:(lia));lia)))|]. split.
   + intro j. unfold sf,sl. pose proof (Nat.mod_upper_bound (U (S j)-9) 4 ltac:(lia)). lia.
   + split;[exact (proj1 hf_two)|]. intros j J. pose proof (Dn (c-j) j ltac:(lia)) as X. replace (j+(c-j)) with c in X by lia. lia.
 - split;[exact Tie|]. split;[exact T|].
   destruct Tp as (E7 & _ & E6 & _).
   assert (H1:hf (M-1)=49) by (unfold hf;replace (S (M-1)) with (k-6) by lia;rewrite E6;reflexivity).
   assert (H2:hf (M-2)=207) by (unfold hf;replace (S (M-2)) with (k-7) by lia;rewrite E7;reflexivity).
   assert (C4:c<=M-2) by (destruct (Nat.eq_dec c (M-1)) as [E|E];[rewrite E,H1 in C2;lia|lia]).
   assert (G:forall e,c+(e+2)<=M -> 13*4^(e+2)-3<hf (M-(e+2))).
   { induction e as [|e IHe];intro E1;[change (0+2) with 2;rewrite H2;change (13*4^2-3) with 205;lia|].
     specialize (IHe ltac:(lia)). pose proof (Tie (M-(S e+2)) ltac:(lia)) as X. replace (S (M-(S e+2))) with (M-(e+2)) in X by lia.
     unfold lin3ex6u_y01h_rows.dt,lin3e565_seed.thirdDate in X. rewrite X. change (S e+2) with (S (e+2)). rewrite Nat.pow_succ_r'. generalize dependent (4^(e+2)). intros. lia. }
   specialize (G (M-c-2) ltac:(lia)). replace (M-c-2+2) with (M-c) in G by lia. replace (M-(M-c)) with c in G by lia. exact G.
Qed.
End Shape.
