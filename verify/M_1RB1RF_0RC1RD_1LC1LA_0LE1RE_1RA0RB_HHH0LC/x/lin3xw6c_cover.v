From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_cover lin3xv1_next lin3xv3_cover lin3xv3_lwin lin3xw6_chain lin3xw6_cover lin3xw6b_cover lin3xw6c_site lin3xw6c_stop lin3e368_origin lin3e83_law lin3e35_kap lin3e787_stop.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3xv1_cover lin3xv3_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xw6c_cover: THE CROSSFOUR GAP IS EMPTY.  R = 2^pK k / w, w = 1021*256*1021*measured k (lastTurn k).
   four_closed: GAP_four (60/13 < R <= 5) always gives StopAt, on pinch and fold:
     75/16 < R      lin3xw6c_stop.four_high_pinch / four_high_fold (any number of dropped markers);
     R = 75/16      impossible (lin3xw6b_cover.no_7516);
     R < 75/16      the late chain lands (lin3xw6b_cover.chain_lands, lin3xw6_cover.four_chain).
   stop_cover8, stop_cover8_next: the stop cover without any CrossFour gap.
   all_false: at a CrossFour stop every gap left in stop_cover8 is false.
   No level cap, no number width. Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
Theorem four_closed n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> GAP_four k -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt (H1 & H2). pose proof (pow_pos k) as A0.
 destruct (Z.lt_trichotomy (16*2^pK k) (75*(1021*256*1021*measured k (lastTurn k)))) as [L|[E|L]].
 - assert (G:GAP_four_low k) by (split;[exact H1|clear - L H2 A0;lia]).
   destruct (lin3xw6_cover.four_chain n0 z Kz Z1 Rt G) as [S|(_ & F)];[exact S|exfalso].
   exact (lin3xw6b_cover.chain_lands k ltac:(clear - Kz;lia) G L F).
 - exfalso. exact (lin3xw6b_cover.no_7516 k E).
 - assert (St:lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour).
   { unfold lin3e787_stop.chooseStop. cbv zeta. set (y:=measured k (lastTurn k)) in *. clearbody y.
     assert (Yp:(0<y)%Z) by (clear - A0 H2;lia).
     destruct (Z.leb_spec (2^pK k) (5*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
     destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
     destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [_|E];[reflexivity|exfalso;clear - E H2;lia]. }
   left. destruct Rt as [M|M];[exact (lin3xw6c_stop.four_high_pinch n0 z Kz Z1 P64 St (conj L H2) M)|exact (lin3xw6c_stop.four_high_fold n0 z Kz Z1 P64 St (conj L H2) M)].
Qed.
Theorem stop_cover8 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (stop_cover n0 z Kz Z1 P64 Rt) as C. pose proof (four_closed n0 z Kz Z1 P64 Rt) as F. cbv zeta in C,F. fold n k in C,F. tauto.
Qed.
Theorem stop_cover8_next n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (lin3xv1_next.stop_cover_next n0 z Kz Z1 P64 Rt) as C. pose proof (four_closed n0 z Kz Z1 P64 Rt) as F. cbv zeta in C,F. fold n k in C,F. tauto.
Qed.
(* every gap left is false when 5*256*1021*y < A <= 5 w *)
Lemma all_false n : let k:=level n in let y:=measured k (lastTurn k) in (5*256*1021*y<2^pK k)%Z -> (2^pK k<=5*(1021*256*1021*y))%Z ->
 ~GAP_two k /\ ~GAP_merge_four k /\ ~GAP_merge_four_odd k /\ ~GAP_rest n.
Proof.
 intros k y H1 H2. pose proof (pow_pos k) as A0. unfold GAP_two,GAP_merge_four,GAP_merge_four_odd,GAP_rest. cbv zeta. fold k y.
 clearbody y. generalize dependent (2^pK k)%Z. intros A H1 H2 A0.
 split;[intros ((_ & B) & _);lia|]. split;[intros (_ & B & _);lia|]. split;[intros (_ & [(B & _)|(B & _)]);lia|]. intros (_ & (_ & B) & _). lia.
Qed.
