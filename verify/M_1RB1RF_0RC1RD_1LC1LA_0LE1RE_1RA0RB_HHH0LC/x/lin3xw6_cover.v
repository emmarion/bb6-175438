From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_cover lin3xv1_next lin3xv3_cover lin3xv3_lwin lin3xw6_chain lin3xw6_stop lin3e368_origin lin3e83_law lin3e35_kap.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3xv1_cover lin3xv3_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xw6_cover: lin3xv3_cover.stop_cover4 with GAP_four_late replaced by the NESTED late crossing of ANY nesting depth (lin3xw6_stop.chain_pinch / chain_fold).
   GAP_four_chain = GAP_four_low (60/13 < R < 19208/4091) and the deterministic deficit chain of the head token lateT k does not land:
   lin3xw6_chain.chainF k (PK k) (PK k) (PK k-1) df = None, df = dfOf k (lateT k): a closed integer statement, no quantifier over windows.
   The late law (m = 0) and lin3xv8's one nested step (m = 1) are the cases es = [e0] and [e0;e1] of chainF.
   stop_cover6 states the cover with GAP_four_chain.  Exact integers, no level cap, no number width.  Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
Definition GAP_four_chain (k:nat) : Prop :=
 GAP_four_low k /\ lin3xw6_chain.chainF k (lin3e35_kap.PK k) (lin3e35_kap.PK k) (lin3e35_kap.PK k-1) (lin3xv3_lwin.dfOf k (lateT k))=None.
Lemma four_chain n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> GAP_four_low k -> StopAt n z \/ GAP_four_chain k.
Proof.
 intros n k Kz Z1 Rt G. pose proof G as (H1 & H2). pose proof (pow_pos k) as A0.
 destruct (lin3xw6_chain.chainF k (lin3e35_kap.PK k) (lin3e35_kap.PK k) (lin3e35_kap.PK k-1) (lin3xv3_lwin.dfOf k (lateT k))) as [es|] eqn:F.
 2:{ right. split;[exact G|exact F]. }
 destruct (lin3xw6_chain.chainF_cons _ _ _ _ _ _ F) as (e0 & es' & ->).
 pose proof (lin3xw6_chain.chainF_ok _ _ _ _ _ _ F) as W.
 assert (St:lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour).
 { unfold lin3e787_stop.chooseStop. cbv zeta. set (y:=measured k (lastTurn k)) in *. clearbody y.
   assert (Yp:(0<y)%Z) by (clear - A0 H2;lia).
   destruct (Z.leb_spec (2^pK k) (5*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|]. destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E|_];[exfalso;clear - H1 Yp E;lia|].
   destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [_|E];[reflexivity|exfalso;clear - E H2 Yp;lia]. }
 left. left. destruct Rt as [M|M].
 - exact (lin3xw6_stop.chain_pinch n0 z e0 es' Kz Z1 St H1 W M).
 - exact (lin3xw6_stop.chain_fold n0 z e0 es' Kz Z1 St H1 W M).
Qed.
Theorem stop_cover6 n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_chain k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (stop_cover4 n0 z Kz Z1 P64 Rt) as C. pose proof (four_chain n0 z Kz Z1 Rt) as F. cbv zeta in C,F. fold n k in C,F.
 unfold GAP_four_late in C. tauto.
Qed.
Theorem stop_cover6_next n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four_chain k \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (stop_cover4_next n0 z Kz Z1 P64 Rt) as C. pose proof (four_chain n0 z Kz Z1 Rt) as F. cbv zeta in C,F. fold n k in C,F.
 unfold GAP_four_late in C. tauto.
Qed.
