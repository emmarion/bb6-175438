From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_cover lin3xv1_next lin3xv3_stop lin3xv3_site lin3xv3_lstop lin3xv3_lwin lin3e368_origin lin3e83_law.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3xv1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv3_cover: lin3xv1_cover.stop_cover with GAP_four (60/13 < R <= 5) shrunk.
   R = 2^pK k / (1021*256*1021*measured).  Step 1 (four_low, the cascade, lin3xv3_stop): GAP_four_low = 60/13 < R < 19208/4091 (4.61538 .. 4.69519).
   Step 2 (four_late, the late crossing, lin3xv3_lstop): GAP_four_late = GAP_four_low and NO depth e0 whose late window lin3xv3_lwin.lateWin holds for the head token lateT k.
   stop_cover4 states the cover with GAP_four_late.  Exact integers, no level cap, no number width.  Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
Definition GAP_four_low (k:nat) : Prop := let w:=(1021*256*1021*measured k (lastTurn k))%Z in (60*w<13*2^pK k /\ 4091*2^pK k<19208*w)%Z.
Lemma four_low n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> GAP_four k -> StopAt n z \/ GAP_four_low k.
Proof.
 intros n k Kz Z1 P64 Rt (H1 & H2). pose proof (pow_pos k) as A0.
 destruct (Z_lt_le_dec (4091*2^pK k) (19208*(1021*256*1021*measured k (lastTurn k)))) as [L|L];[right;split;assumption|].
 assert (St:lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour).
 { unfold lin3e787_stop.chooseStop. cbv zeta. set (y:=measured k (lastTurn k)) in *. clearbody y.
   assert (Yp:(0<y)%Z) by (clear - A0 H2;lia).
   destruct (Z.leb_spec (2^pK k) (5*y)) as [E|_];[exfalso;clear - L Yp E H1;lia|]. destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E|_];[exfalso;clear - Yp E H1;lia|].
   destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E|_];[exfalso;clear - Yp E H1;lia|]. destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E|_];[exfalso;clear - Yp E H1;lia|].
   destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [_|E];[reflexivity|exfalso;clear - E H2;lia]. }
 left. left. destruct Rt as [M|M];[exact (lin3xv3_stop.four_drop_pinch n0 z Kz Z1 P64 St (conj L H2) M)|exact (lin3xv3_stop.four_drop_fold n0 z Kz Z1 P64 St (conj L H2) M)].
Qed.
(* the head token of a CrossFour stop: tokJ at (firstIndex (18+4q) + 6, d + 4), d = 3+2(q+2); its amount is 1021*256*1021*measured *)
Definition lateT (k:nat) : Z := let q:=lastTurn k in lin3e83_law.tokJ k (lin3e368_origin.firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2).
Definition GAP_four_late (k:nat) : Prop := GAP_four_low k /\ forall e0,~lin3xv3_lwin.lateWin k e0 (lateT k).
Lemma win_dec k e0 t : lin3xv3_lwin.lateWin k e0 t \/ ~lin3xv3_lwin.lateWin k e0 t.
Proof.
 unfold lin3xv3_lwin.lateWin. cbv zeta.
 apply Decidable.dec_and;[apply Nat.lt_decidable|].
 apply Decidable.dec_and;[apply Decidable.dec_and;apply Z.le_decidable|].
 apply Decidable.dec_and;apply Z.le_decidable.
Qed.
Lemma win_search k t B : (exists e0,lin3xv3_lwin.lateWin k e0 t) \/ (forall e0,e0<B -> ~lin3xv3_lwin.lateWin k e0 t).
Proof.
 induction B as [|B IH];[right;intros e0 E;lia|]. destruct IH as [IH|IH];[left;exact IH|].
 destruct (win_dec k B t) as [W|W];[left;exists B;exact W|right;intros e0 E;destruct (Nat.eq_dec e0 B) as [->|N];[exact W|apply IH;lia]].
Qed.
Lemma four_late n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> GAP_four_low k -> StopAt n z \/ GAP_four_late k.
Proof.
 intros n k Kz Z1 Rt G. pose proof G as (H1 & H2). pose proof (pow_pos k) as A0.
 destruct (win_search k (lateT k) (lin3e35_kap.P0K k)) as [(e0 & W)|NW];[|right;split;[exact G|intros e0 W;exact (NW e0 (proj1 W) W)]].
 assert (St:lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour).
 { unfold lin3e787_stop.chooseStop. cbv zeta. set (y:=measured k (lastTurn k)) in *. clearbody y.
   assert (Yp:(0<y)%Z) by (clear - A0 H2;lia).
   destruct (Z.leb_spec (2^pK k) (5*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [_|E];[reflexivity|exfalso;clear - E H2 Yp;lia]. }
 left. left. destruct Rt as [M|M].
 - exact (lin3xv3_lstop.late_pinch n0 z e0 Kz Z1 St H1 W M).
 - exact (lin3xv3_lstop.late_fold n0 z e0 Kz Z1 St H1 W M).
Qed.
Theorem stop_cover4_drop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_low k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (stop_cover n0 z Kz Z1 P64 Rt) as C. pose proof (four_low n0 z Kz Z1 P64 Rt) as F. cbv zeta in C,F. fold n k in C,F. tauto.
Qed.
Theorem stop_cover4 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_late k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (stop_cover4_drop n0 z Kz Z1 P64 Rt) as C. pose proof (four_late n0 z Kz Z1 Rt) as F. cbv zeta in C,F. fold n k in C,F. tauto.
Qed.
Theorem stop_cover4_next n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_late k \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (lin3xv1_next.stop_cover_next n0 z Kz Z1 P64 Rt) as C. pose proof (four_low n0 z Kz Z1 P64 Rt) as F. pose proof (four_late n0 z Kz Z1 Rt) as G. cbv zeta in C,F,G. fold n k in C,F,G. tauto.
Qed.
