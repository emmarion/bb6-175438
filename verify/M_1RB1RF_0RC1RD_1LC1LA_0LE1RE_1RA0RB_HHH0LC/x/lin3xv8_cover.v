From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_cover lin3xv1_next lin3xv3_cover lin3xv3_lwin lin3xv8_nwin lin3xv8_fstop lin3e368_origin lin3e83_law lin3e35_kap.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3xv1_cover lin3xv3_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv8_cover: lin3xv3_cover.stop_cover4 with GAP_four_late shrunk by the NESTED late crossing, one nested step (lin3xv8_fstop).
   GAP_four_nest = GAP_four_late and no depths (e0, e1) whose nested window lin3xv8_nwin.nestWin holds for the head token lateT k.
   stop_cover5 states the cover with GAP_four_nest.  Exact integers, no level cap, no number width.  Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
Definition GAP_four_nest (k:nat) : Prop := GAP_four_late k /\ forall e0 e1,~lin3xv8_nwin.nestWin k e0 e1 (lateT k).
Lemma nest_search1 k t e0 B : (exists e1,lin3xv8_nwin.nestWin k e0 e1 t) \/ (forall e1,e1<B -> ~lin3xv8_nwin.nestWin k e0 e1 t).
Proof.
 induction B as [|B IH];[right;intros e1 E;lia|]. destruct IH as [IH|IH];[left;exact IH|].
 destruct (lin3xv8_nwin.nest_dec k e0 B t) as [W|W];[left;exists B;exact W|right;intros e1 E;destruct (Nat.eq_dec e1 B) as [->|N];[exact W|apply IH;lia]].
Qed.
Lemma nest_search k t B1 B2 : (exists e0 e1,lin3xv8_nwin.nestWin k e0 e1 t) \/ (forall e0 e1,e0<B1 -> e1<B2 -> ~lin3xv8_nwin.nestWin k e0 e1 t).
Proof.
 induction B1 as [|B1 IH];[right;intros e0 e1 E;lia|]. destruct IH as [IH|IH];[left;exact IH|].
 destruct (nest_search1 k t B1 B2) as [(e1 & W)|W];[left;exists B1,e1;exact W|].
 right. intros e0 e1 E0 E1. destruct (Nat.eq_dec e0 B1) as [->|N];[exact (W e1 E1)|apply IH;lia].
Qed.
Lemma four_nest n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> GAP_four_late k -> StopAt n z \/ GAP_four_nest k.
Proof.
 intros n k Kz Z1 Rt G. pose proof G as ((H1 & H2) & _). pose proof (pow_pos k) as A0.
 destruct (nest_search k (lateT k) (lin3e35_kap.P0K k) (lin3e35_kap.PK k)) as [(e0 & e1 & W)|NW].
 2:{ right. split;[exact G|]. intros e0 e1 W. pose proof W as (E0 & E1 & _). exact (NW e0 e1 E0 ltac:(lia) W). }
 assert (St:lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour).
 { unfold lin3e787_stop.chooseStop. cbv zeta. set (y:=measured k (lastTurn k)) in *. clearbody y.
   assert (Yp:(0<y)%Z) by (clear - A0 H2;lia).
   destruct (Z.leb_spec (2^pK k) (5*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [_|E];[reflexivity|exfalso;clear - E H2 Yp;lia]. }
 left. left. destruct Rt as [M|M].
 - exact (lin3xv8_fstop.nest_pinch n0 z e0 e1 Kz Z1 St H1 W M).
 - exact (lin3xv8_fstop.nest_fold n0 z e0 e1 Kz Z1 St H1 W M).
Qed.
Theorem stop_cover5 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_nest k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (stop_cover4 n0 z Kz Z1 P64 Rt) as C. pose proof (four_nest n0 z Kz Z1 Rt) as F. cbv zeta in C,F. fold n k in C,F. tauto.
Qed.
Theorem stop_cover5_next n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_nest k \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (stop_cover4_next n0 z Kz Z1 P64 Rt) as C. pose proof (four_nest n0 z Kz Z1 Rt) as F. cbv zeta in C,F. fold n k in C,F. tauto.
Qed.
