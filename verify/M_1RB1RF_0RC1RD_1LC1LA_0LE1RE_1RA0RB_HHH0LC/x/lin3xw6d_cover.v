From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_cover lin3xv1_next lin3ya8_z_xv1_cover lin3ya1_open lin3ya5_cover lin3ya5_side lin3xw2_cover lin3xw6c_cover lin3xw6c_real lin3xv3_lsite lin3y03_num lin3e92_crossz lin3e699_pin lin3e699_guard lin3e83_law lin3e35_kap lin3e787_stop.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e257_measured.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xw6d_cover: THE STOP COVER WITH THE LADDER'S STRIPS AS THE ONLY MERGEFOUR GAP.  R = 2^pK k / w, w = 1021*256*1021*measured k (lastTurn k).
   stop_cover9: stop_cover8 of lin3xw6c (no CrossFour gap) joined with lin3xw2's ladder (stop_cover_rung):
     StopAt (base of lin3ya8) \/ GAP_two \/ (GAP_merge_four /\ rungLeft) \/ (GAP_odd /\ rungLeft) \/ (GAP_rest /\ rungLeft).
   So GAP_merge_four_odd and GAP_rest of stop_cover8 are left ONLY inside rungLeft (a statement in a and w alone).
   odd_strips: on k mod 8 = 2 that leftover is one of 8 explicit strips of 2400 w / A (oddStrip):
     459.99..460.03, and |2048000 w - (409600 - 25 c) A| < 8 A for c = 512, 576 (465, 463.125: GAP_odd) and c = 640, 656, 672, 676, 680, 681 (461.25 .. 460.05: GAP_rest).
   stop_cover9_rung: with ~rungLeft k as a named premise (the number statement owned by stage lin3xx5) only StopAt or GAP_two is left.
   Real levels: gaps9_false at 118 (pinch), 146 (pinch, k mod 8 = 2) and 143 (fold), from the CrossFour stop test (lin3y03_num.stopT), and stop_146 from the cover.
   No level cap, no number width, no level proved.  Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation rungLeft := lin3xw2_cover.rungLeft.
Local Notation GAP_odd := lin3ya5_cover.GAP_odd.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
(* 1. a stop over the old pass base is a stop over the new one *)
Lemma stop_old_new n z : lin3xv1_cover.StopAt n z -> lin3ya8_z_xv1_cover.StopAt n z.
Proof.
 unfold lin3xv1_cover.StopAt,lin3ya8_z_xv1_cover.StopAt. cbv zeta. intros [H|(M & F & H)];[left|right;split;[exact M|split;[exact F|]]];apply lin3ya1_open.stop_new;exact H.
Qed.
(* 2. the cover *)
Definition stopGap9 (n:nat) : Prop := let k:=level n in
 lin3xv1_cover.GAP_two k \/ (lin3xv1_cover.GAP_merge_four k /\ rungLeft k) \/ (GAP_odd k /\ rungLeft k) \/ (lin3xv1_cover.GAP_rest n /\ rungLeft k).
Theorem stop_cover9 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3ya8_z_xv1_cover.StopAt n z \/ stopGap9 n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (lin3xw2_cover.stop_cover_rung n0 z Kz Z1 P64 Rt) as C. pose proof (lin3xw6c_cover.four_closed n0 z Kz Z1 P64 Rt) as F.
 cbv zeta in C,F. fold n k in C,F. unfold stopGap9. cbv zeta. fold n k.
 destruct C as [C|[C|[C|C]]];[left;exact C|right;left;exact C|left;apply stop_old_new;exact (F C)|right;right;exact C].
Qed.
(* 3. without the ladder's strips *)
Theorem stop_cover9_rung n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> ~rungLeft k ->
 lin3ya8_z_xv1_cover.StopAt n z \/ lin3xv1_cover.GAP_two k.
Proof. intros n k Kz Z1 P64 Rt NR. destruct (stop_cover9 n0 z Kz Z1 P64 Rt) as [S|G];[left;exact S|]. unfold stopGap9 in G. cbv zeta in G. fold n k in G. tauto. Qed.
(* 4. the odd strips, exactly *)
Definition oddCuts : list Z := [512;576;640;656;672;676;680;681]%Z.
Definition oddStrip (A w:Z) : Prop := ((20480*460*A<49154400*w /\ 2048000*w<392558*A) \/ exists c,In c oddCuts /\ (409600-25*c-8)*A<2048000*w<(409600-25*c+8)*A)%Z.
Lemma side_two k : k mod 8=2 -> lin3ya5_side.sideOf k=true.
Proof. intro M. unfold lin3ya5_side.sideOf. rewrite M. reflexivity. Qed.
Theorem odd_strips n : let k:=level n in let w:=(1021*256*1021*measured k (lastTurn k))%Z in
 rungLeft k -> GAP_odd k \/ lin3xv1_cover.GAP_rest n -> k mod 8=2 /\ oddStrip (2^pK k) w.
Proof.
 intros k w L G. assert (M:k mod 8=2) by (destruct G as [(M & _)|(M & _)];exact M). split;[exact M|].
 assert (U:(2400*w<=472*2^pK k /\ 4590*2^pK k<24000*w)%Z \/ (4631*2^pK k<24000*w /\ 2400*w<=472*2^pK k)%Z).
 { destruct G as [(_ & G)|(_ & G & _)];[right;exact G|left;fold k w in G;lia]. }
 pose proof (lin3xw2_cover.pK_pos k) as A0.
 unfold rungLeft,lin3xw2_cover.rungStrip in L. rewrite (side_two k M) in L. fold w in L. unfold oddStrip.
 generalize dependent (2^pK k)%Z. intros A L U A0. simpl lin3xw2_room.unitB in L. simpl lin3ya5_price.sideTop in L.
 destruct L as [L|(c & I & L)];[left;lia|right]. unfold lin3xw2_cover.innerCuts in I.
 destruct I as [<-|I];[exfalso;lia|]. exists c. split;[exact I|lia].
Qed.
(* 5. real levels: every gap of stop_cover9 is false at a CrossFour stop *)
Local Notation gaps9False n := (~lin3xv1_cover.GAP_two (level n) /\ ~(lin3xv1_cover.GAP_merge_four (level n) /\ rungLeft (level n)) /\
 ~(GAP_odd (level n) /\ rungLeft (level n)) /\ ~(lin3xv1_cover.GAP_rest n /\ rungLeft (level n))).
Lemma four_false9 n Q : 7<=level n -> lin3y03_num.stopT (level n) lin3y03_num.Four Q=true -> gaps9False n.
Proof.
 intros K T. pose proof (lin3y03_num.stop_ok _ _ Q K T) as (_ & St & _).
 destruct (lin3xv3_lsite.four_mode _ _ St) as (A & B).
 destruct (lin3xw6c_cover.all_false n ltac:(exact A) ltac:(lia)) as (F1 & F2 & _ & F4).
 split;[exact F1|]. split;[tauto|]. split;[|tauto]. intros ((_ & _ & G) & _). revert A B G. generalize (measured (level n) (lastTurn (level n))) (2^pK (level n))%Z. intros y a A B G. lia.
Qed.
Definition Q146 := 1694981468553049346653588271996776831522201088888721530710905572533603280850115635960325%Z.
Lemma test146 : lin3y03_num.stopT 146 lin3y03_num.Four Q146=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma gaps9_false_118 : gaps9False 114.
Proof. exact (four_false9 114 lin3xw6c_real.Q118 ltac:(unfold level;lia) lin3xw6c_real.test118). Qed.
Lemma gaps9_false_146 : gaps9False 142.
Proof. exact (four_false9 142 Q146 ltac:(unfold level;lia) test146). Qed.
Lemma gaps9_false_143 : gaps9False 139.
Proof. exact (four_false9 139 lin3xw6c_real.Q143 ltac:(unfold level;lia) lin3xw6c_real.test143). Qed.
Lemma P64_146 : (64<=pK (level 142))%Z.
Proof. pose proof (lin3e92_crossz.pK_big (level 142) ltac:(unfold level;lia)). unfold level in *. lia. Qed.
Lemma no_gap9 n : gaps9False n -> ~stopGap9 n.
Proof. intros (F1 & F2 & F3 & F4) G. unfold stopGap9 in G. destruct G as [G|[G|[G|G]]];[exact (F1 G)|exact (F2 G)|exact (F3 G)|exact (F4 G)]. Qed.
Theorem stop_146 : lin3ya8_z_xv1_cover.StopAt 142 139.
Proof.
 destruct (stop_cover9 141 139 eq_refl ltac:(lia) P64_146 (or_introl eq_refl)) as [S|G];[exact S|].
 exfalso. exact (no_gap9 142 gaps9_false_146 G).
Qed.
