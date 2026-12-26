(* lin3xw1_two (stage lin3xw1): ROW TWO OF THE CHILD from its kind alone, at any front below (TwoKid of lin3ya4_prop).
   two_ok    : lin3e786_test.secondOK, the row coordinate's condition on row two.
   two_kid   : row two is paid, odd or spent (not carry) and its deadline is at least five dates on -> TwoKid.
   two_paid  : paid row two -> the row-two premises of the occupied roots; two_late : and read one call later (C = 3 mod 4).
   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xw1_row lin3xw1_gone lin3xu0_row lin3xu0_state lin3xu0_walk lin3xe2_row lin3xv6_kind lin3xv6_link lin3xt3_two lin3ya8_z_xt3_two lin3x04_dec lin3v18_second lin3ya8_z_xs9_kid lin3xs9_kid lin3w24_tight lin3w07_pair lin3e728_guard lin3ya4_prop lin3e786_test lin3e786_switch lin3e772_index lin3e762_edge lin3xs6_z_w56_head lin3ya0_width lin3w11_rows.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From L3 Require Import lin3e41_tow lin3e9_unit lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3xu0_state lin3xv6_kind lin3xv6_link lin3xw1_gone.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation level := lin3e221_loop.level.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation tollL := lin3e227_upper.tollL.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate horizonX initialUpper lin3e668_law.finalCall.
Lemma deadline k : rM k 0=S (finalK k). Proof. reflexivity. Qed.
Section Two.
Variable k : nat.
Hypothesis K : 7<=k.
Hypothesis G : Good k 0.
Hypothesis Nc : kindOf k 0<>Carry.
Hypothesis Far : rU k 0+5<=rM k 0.
Lemma two_paid : kindOf k 0=Paid -> lin3e786_switch.secondToll k=true /\ 0<wideMarker (secondD k) (initialUpper k) (finalK k) /\
 5<=S (finalK k-horizonX k) /\ lin3w24_tight.endsPaid k (lin3e671_law.rootDate k) /\ (tollL (dP (secondD k))<=rowPrice (secondD k) (initialUpper k) (horizonX k))%Z /\ 2*(8*k+64)<=horizonX k.
Proof.
 destruct G as (U13 & F & Z0). intro E. rewrite E in F. destruct F as (Lt & Pd). pose proof (lin3ya2_lean.row_zero_big k K) as Bg.
 change (rU k 0) with (horizonX k) in *. change (rD k 0) with (secondD k) in *. change (rR k 0) with (initialUpper k) in *. rewrite deadline in *. replace (S (finalK k)-1) with (finalK k) in Z0 by lia.
 assert (H2:2<=horizonX k/2) by (apply Nat.div_le_lower_bound;lia).
 split;[unfold lin3e786_switch.secondToll;cbv zeta;apply Z.leb_le;exact Pd|]. split.
 { apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact Z0]. }
 split;[lia|]. split;[exact (conj H2 (conj Pd Z0))|]. split;[exact Pd|lia].
Qed.
Lemma two_ok : lin3e786_test.secondOK k=true.
Proof.
 unfold lin3e786_test.secondOK. cbv zeta. destruct G as (_ & F & _). destruct (kindOf k 0) eqn:E;cbn [Fact] in F.
 - rewrite (proj1 (two_paid E)). reflexivity.
 - unfold kindOf in E. destruct (_ =? _);[discriminate|]. destruct (_ <=? _)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_ =? 2);discriminate.
 - change (rU k 0=rM k 0) in F. lia.
 - destruct F as (_ & Od & _). change (rU k 0) with (horizonX k) in Od. rewrite Od. rewrite orb_true_r. reflexivity.
 - destruct F as (_ & M4 & Ch). change (rU k 0) with (horizonX k) in *. rewrite M4. change (rD k 0) with (secondD k) in Ch. change (rR k 0) with (initialUpper k) in Ch.
   apply orb_true_intro. right. apply andb_true_intro. split;[reflexivity|]. apply Z.leb_le. exact Ch.
 - exfalso. exact (Nc eq_refl).
Qed.
Lemma toll_no : (rowPrice (rD k 0) (rR k 0) (rU k 0)<tollL (dP (rD k 0)))%Z -> lin3e786_switch.secondToll k=false.
Proof. intro H. unfold lin3e786_switch.secondToll. cbv zeta. apply Z.leb_gt. exact H. Qed.
Lemma two_odd_of : kindOf k 0=Odd -> lin3xt3_two.oddTwo k.
Proof.
 destruct G as (_ & F & _). intro E. rewrite E in F. destruct F as (_ & Od & Jm & Cap & Ch & Toll & Ma & Mb). pose proof (lin3ya2_lean.row_zero_big k K) as Bg. pose proof (toll_no Ch) as St.
 change (rU k 0) with (horizonX k) in *. change (rD k 0) with (secondD k) in *. change (rR k 0) with (initialUpper k) in *. rewrite deadline in *. replace (S (finalK k)-1) with (finalK k) in Mb by lia.
 assert (Hs:S (horizonX k)/2=S (horizonX k/2)) by exact (lin3w48_c_w18_low.half_odd _ Od).
 split;[exact St|]. split;[exact Od|]. split.
 { intros _. split;[exact Cap|]. intros _. left. rewrite <-Hs. exact Ma. }
 split;[lia|]. split;[lia|]. split;[exact Toll|]. exact (conj Ma Mb).
Qed.
Lemma two_low_of : kindOf k 0=Spent -> lin3x04_dec.lowDec k.
Proof.
 destruct G as (_ & F & _). intro E. rewrite E in F. destruct F as (Ev & M4 & _). pose proof (lin3ya2_lean.row_zero_big k K) as Bx. assert (Lt:rU k 0<rM k 0) by lia.
 pose proof (lin3xw1_row.even_keep k 0 K ltac:(lia) Lt Ev) as Kp. pose proof (lin3xw1_row.even_half k 0 K ltac:(lia) Lt Ev) as Wx.
 pose proof (lin3xu0_row.row_clear k 0 (S (rU k 0)) K ltac:(lia) ltac:(lia)) as Cl. pose proof (toll_no (proj1 (proj2 (proj2 (proj2 (proj2 Ev)))))) as St.
 rewrite deadline in *. replace (S (finalK k)-S (rU k 0)) with (finalK k-rU k 0) in Kp by lia.
 unfold lin3x04_dec.lowDec. cbv zeta. split;[exact M4|]. split;[exact St|]. split;[change (horizonX k) with (rU k 0);lia|]. split;[exact Wx|]. split;[exact Cl|exact Kp].
Qed.
End Two.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Theorem two_kid n z : let k:=level n in k=z+7 -> Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> exists mg fr3,(22<=mg<=23)%Z /\ lin3ya4_prop.TwoKid n mg fr3.
Proof.
 intros k Kz G Nc Far. assert (K:7<=k) by lia.
 destruct (kindOf k 0) eqn:E.
 - destruct (two_paid k K G Far E) as (St & Wm & E5 & Ep & _). do 2 eexists. split;[|exact (lin3ya4_prop.two_second n z Kz St Wm (or_intror (conj E5 Ep)))]. pose proof (lin3f27_fold.botMg_bound (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k))). unfold k in *. cbv zeta. lia.
 - exfalso. unfold kindOf in E. destruct (_ =? _);[discriminate|]. destruct (_ <=? _)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_ =? 2);discriminate.
 - exfalso. destruct G as (_ & F & _). rewrite E in F. change (rU k 0=rM k 0) in F. lia.
 - do 2 eexists. split;[|intro fr;exact (lin3ya8_z_xt3_two.two_odd n z Kz (two_odd_of k K G Far E) fr)]. apply lin3xt3_kid.mg_range.
 - do 2 eexists. split;[|intro fr;exact (lin3ya8_z_xt3_two.two_low n z fr Kz (two_low_of k K G Far E))]. apply lin3xt3_kid.mg_range.
 - exfalso. exact (Nc eq_refl).
Qed.
Theorem two_late n z : let k:=level n in k=z+7 -> Good k 0 -> kindOf k 0=Paid -> rU k 0+5<=rM k 0 -> wideMarker (secondD k) (initialUpper k) (horizonX k)+2<=horizonX k/2 ->
 lin3e671_law.rootDate k mod 4=3 -> 20<=lin3e671_law.rootDate k -> (lin3x05_guard.contact k<=4*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 lin3e786_switch.secondToll k=true /\ exists mg fr3,(22<=mg<=23)%Z /\ lin3xs6_z_w56_head.childSecondX n mg fr3 /\ mg=(21+lin3f27_link.botMg (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)))%Z /\
  fr3=lin3f27_link.botFront lin3f27_link.FE (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Proof.
 intros k Kz G E Far Ma M3 C20 X4. assert (K:7<=k) by lia. destruct (two_paid k K G Far E) as (St & Wm & E5 & (E2 & _ & E0) & Pd & Bg). split;[exact St|].
 do 2 eexists. split;[|split;[|split;reflexivity]]. { pose proof (lin3f27_fold.botMg_bound (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k))). lia. }
 apply (second_later n z Kz M3 C20);[|exact X4|].
 - unfold paidTwo. cbv zeta. fold k. split;[exact Bg|]. split;[clear -E5;lia|]. exact (conj Pd (conj Ma Wm)).
 - split;[exact E5|]. split;[exact E2|]. split;[|exact E0]. apply over_mark;[exact (proj1 (proj1 (lin3xu0_row.row_plain k 0 K ltac:(lia))))|exact (lin3xw1_row.row_capital k 0 K ltac:(lia) ltac:(clear -Far;lia))|exact Ma].
Qed.
End WidthS.
