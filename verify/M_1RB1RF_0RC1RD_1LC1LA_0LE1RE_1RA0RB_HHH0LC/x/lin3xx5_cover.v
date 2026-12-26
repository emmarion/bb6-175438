From BusyCoq Require BB62 Individual62 TM.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e35_kap.
From L3 Require lin3ya5_price lin3ya5_side lin3ya5_cover lin3xw2_room lin3xw2_cover lin3xv1_cover lin3ya8_z_xv1_cover lin3ya8_z_xu1_kid lin3ya3_z_xs4_stop.
From L3 Require lin3e699_guard lin3e699_pin lin3e83_law lin3y03_kid lin3y03_num.
From L3 Require lin3xw6d_cover lin3xx8_cover.
From L3 Require lin3xx5_num lin3xx5_side.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation sideOf := lin3ya5_side.sideOf.
Local Notation rungLeft := lin3xw2_cover.rungLeft.
Local Notation rungStrip := lin3xw2_cover.rungStrip.
(* lin3xx5_cover: THE ORDINARY ORIGIN'S STOP WITHOUT THE STRIPS.
   strip_band      : a rung strip lies inside the band 11 a <= 75 Y, 5 Y < a, so rungLeft k gives lin3xx5_num.exactDrop k (lastTurn k).
   left_stop_reg   : rungLeft k gives the pinch / fold stop StopOK (the strips are not empty in number; the stop is proved on them).
   left_stop_kid   : rungLeft k gives the child's stop StopM.
   rungLeft_dec    : rungLeft k \/ ~rungLeft k (finitely many integer comparisons; no axiom).
   stop_cover10    : with lin3xw6d_cover.stop_cover9_rung: StopAt or GAP_two, no other gap (GAP_two false at 114, 142, 139: gap_two_false).
   kid_cover11     : with lin3xx8_cover.kid_cover10: the child's stop StopM, no gap at all.
   No level cap, no number width.  Not a statement that the machine never halts. *)
Lemma strip_band b a Y : (0<a -> rungStrip b a Y -> 11*a<=75*Y /\ 5*Y<a)%Z.
Proof.
 intros A S. unfold rungStrip,lin3xw2_room.unitB,lin3ya5_price.sideTop,lin3xw2_cover.innerCuts in S.
 destruct b;(destruct S as [S|(c & Ic & S)];[clear - A S;lia|];cbn [In] in Ic;
  repeat (destruct Ic as [<-|Ic];[clear - A S;lia|]);destruct Ic).
Qed.
Lemma left_drop k : rungLeft k -> lin3xx5_num.exactDrop k (lastTurn k).
Proof.
 intro L. unfold rungLeft in L. pose proof (lin3xw2_cover.pK_pos k) as A.
 destruct (strip_band _ _ _ A L) as (Lo & Hi). split;assumption.
Qed.
Theorem left_stop_reg n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 rungLeft k -> lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)).
Proof. intros n k Kz Z1 P64 Rt L. exact (lin3xx5_side.exact_stop n0 z Kz Z1 P64 Rt (left_drop k L)). Qed.
Theorem left_stop_kid n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> rungLeft k ->
 lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Four (lastTurn k)) (lin3y03_kid.cbOf lin3y03_num.Four (PK k)).
Proof. intros k Kz M P64 L. exact (lin3xx5_side.exact_stop_kid n z Kz M P64 (left_drop k L)). Qed.
Lemma ex_in_dec (P:Z->Prop) (l:list Z) : (forall c,P c \/ ~P c) -> (exists c,In c l /\ P c) \/ ~(exists c,In c l /\ P c).
Proof.
 intro D. induction l as [|x l IH].
 - right. intros (c & [] & _).
 - destruct (D x) as [Px|Nx];[left;exists x;split;[left;reflexivity|exact Px]|].
   destruct IH as [(c & I & Pc)|N];[left;exists c;split;[right;exact I|exact Pc]|].
   right. intros (c & [<-|I] & Pc);[exact (Nx Pc)|exact (N (ex_intro _ c (conj I Pc)))].
Qed.
Lemma strip_dec b a Y : rungStrip b a Y \/ ~rungStrip b a Y.
Proof.
 unfold rungStrip. cbv zeta.
 assert (L2:forall x y u v:Z,(x<y/\u<v)%Z \/ ~(x<y/\u<v)%Z) by (intros x y u v;destruct (Z_lt_dec x y), (Z_lt_dec u v);tauto).
 destruct (L2 (20480*lin3ya5_price.sideTop b*a)%Z (49154400*Y)%Z (2048000*Y)%Z ((409600-17050*lin3xw2_room.unitB b+8)*a)%Z) as [H|H];[left;left;exact H|].
 destruct (ex_in_dec (fun c=>((409600-25*c*lin3xw2_room.unitB b-8)*a<2048000*Y<(409600-25*c*lin3xw2_room.unitB b+8)*a)%Z) lin3xw2_cover.innerCuts) as [E|E].
 - intro c. apply L2.
 - left;right;exact E.
 - right. intros [Q|Q];[exact (H Q)|exact (E Q)].
Qed.
Lemma rungLeft_dec k : rungLeft k \/ ~rungLeft k.
Proof. apply strip_dec. Qed.
Theorem stop_cover10 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3ya8_z_xv1_cover.StopAt n z \/ lin3xv1_cover.GAP_two k.
Proof.
 intros n k Kz Z1 P64 Rt. destruct (rungLeft_dec k) as [L|NL].
 - left. left. exact (left_stop_reg n0 z Kz Z1 P64 Rt L).
 - exact (lin3xw6d_cover.stop_cover9_rung n0 z Kz Z1 P64 Rt NL).
Qed.
Theorem kid_cover11 n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb.
Proof.
 intros k Kz M P64. destruct (lin3xx8_cover.kid_cover10 n z Kz M P64) as [H|(_ & L)];[exact H|].
 do 2 eexists. exact (left_stop_kid n z Kz M P64 L).
Qed.
Lemma gap_two_false : ~lin3xv1_cover.GAP_two (level 114) /\ ~lin3xv1_cover.GAP_two (level 142) /\ ~lin3xv1_cover.GAP_two (level 139).
Proof. split;[exact (proj1 lin3xw6d_cover.gaps9_false_118)|split;[exact (proj1 lin3xw6d_cover.gaps9_false_146)|exact (proj1 lin3xw6d_cover.gaps9_false_143)]]. Qed.
