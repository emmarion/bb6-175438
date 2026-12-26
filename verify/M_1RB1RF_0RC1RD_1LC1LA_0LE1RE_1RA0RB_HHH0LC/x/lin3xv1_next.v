From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_date lin3xv1_cover lin3xs4_stop lin3xs4_more lin3xs8_grest lin3xs8_sharp lin3xs8_window lin3xs8_ladder lin3b1_jump lin3e216_room lin3e105_skel lin3e136_gap lin3e111_conv lin3e787_stop lin3e699_guard lin3e699_pin lin3e705_end lin3e705_gate lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e93_sweep lin3xv1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv1_next (stage lin3xv1): stop_cover with the one law of the short word of stage lin3xs8 (lin3xs8_grest.short_pass, pinch, k = 2 mod 8, room condition restClear), in place of the tight law and the room law: GAP_rest shrinks to five slivers.
   Stage lin3xs8 was still open when this was written; lin3xv1_cover too calls three of its lemmas (hand-over from the date band to rest: sharp_rest, hband_short, short_stop).  Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation restClear := lin3xs8_grest.restClear.
Local Notation LL w := (Z.of_N (lin3b1_jump.LpN w)).
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK.
Section Gaps.
Variable n : nat.
Local Notation k := (level n).
Local Notation A := (2^pK k)%Z.
Local Notation x := (1021*measured k (lastTurn k))%Z.
Local Notation w := (1021*256*1021*measured k (lastTurn k))%Z.
Definition sliver (lo hi:Z) : Prop := (lo*A<2400000*w /\ 2400000*w<hi*A)%Z.
(* MergeFour, k = 2 mod 8: the two ends as before, and between them five slivers of width 86, 8, 8, 8, 7 in 2400000/R, and in them only where the room of the short word stands at a switch *)
Definition NEXT_merge_four_odd : Prop := k mod 8=2 /\
 ((5*w<A /\ 4631*A<24000*w)%Z \/ (24000*w<4212*A /\ 11*A<=75*w)%Z \/
  ((sliver 459998 460084 \/ sliver 460193 460201 \/ sliver 460310 460318 \/ sliver 460779 460787 \/ sliver 461248 461255) /\ ~restClear n (lastTurn k))).
End Gaps.
Lemma bounded_dec (P:nat->Prop) : (forall i,P i \/ ~P i) -> forall N,(forall i,i<N -> P i) \/ ~(forall i,i<N -> P i).
Proof.
 intros D N. induction N as [|N [IH|IH]];[left;intros i H;lia| |right;intro H;apply IH;intros i I;apply H;lia].
 destruct (D N) as [H|H];[left;intros i I;destruct (Nat.eq_dec i N) as [->|Ne];[exact H|apply IH;lia]|right;intro G;apply H;apply G;lia].
Qed.
Lemma L_ge w : (Z.of_nat w<=LL w)%Z.
Proof. induction w as [|w IH];[apply N2Z.is_nonneg|]. pose proof (lin3xs8_window.L_low (S w) w ltac:(lia)). lia. Qed.
Lemma edge_dec ka d : lin3xs8_ladder.offEdge ka d \/ ~lin3xs8_ladder.offEdge ka d.
Proof.
 set (c:=(p4 (P0K ka)+3)%Z). set (Q:=fun w=>P0K ka+2<=w -> (c<=Z.abs (d-5*LL w) /\ c<=Z.abs (d-2*LL w))%Z).
 assert (D:forall i,Q i \/ ~Q i).
 { intro i. unfold Q. destruct (le_lt_dec (P0K ka+2) i) as [H|H];[|left;intro;lia].
   destruct (Z_le_gt_dec c (Z.abs (d-5*LL i)));[|right;intro G;specialize (G H);lia]. destruct (Z_le_gt_dec c (Z.abs (d-2*LL i)));[left;auto|right;intro G;specialize (G H);lia]. }
 destruct (bounded_dec Q D (Z.to_nat (Z.abs d+c)+1)) as [H|H].
 - left. intros w W. destruct (le_lt_dec (Z.to_nat (Z.abs d+c)+1) w) as [B|B];[|exact (H w B W)].
   pose proof (L_ge w) as G. assert (C:(0<c)%Z) by (unfold c;pose proof (lin3e111_conv.p4_pos (P0K ka));lia). fold c. clear - G B C. lia.
 - right. intro G. apply H. intros i _. exact (G i).
Qed.
Lemma clear_dec n q : restClear n q \/ ~restClear n q.
Proof.
 unfold lin3xs8_grest.restClear. cbv zeta. destruct (edge_dec (level n) (lin3xs8_grest.restGap n q)) as [E|E];[|right;tauto].
 set (d:=lin3xs8_grest.restGap n q). set (b:=(- (p4 (P0K (level n))+3))%Z). set (e:=(2*LL (P0K (level n)+2)+p4 (P0K (level n)))%Z).
 destruct (Z_le_gt_dec d b) as [H|H];[left;split;[left;exact H|exact E]|]. destruct (Z_lt_le_dec e d) as [G|G];[left;split;[right;exact G|exact E]|].
 right. intros ([X|X] & _);[clear - X H|clear - X G];lia.
Qed.
Theorem stop_cover_next n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four k \/ GAP_merge_four k \/ NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. assert (K:7<=k) by (clear - Kz;lia). pose proof (pow_pos k) as A0.
 pose proof (stop_cover n0 z Kz Z1 P64 Rt) as C. cbv zeta in C. fold n k in C.
 destruct C as [C|[C|[C|[C|C]]]].
 - left. exact C.
 - tauto.
 - tauto.
 - tauto.
 - assert (M:k mod 8=2) by (destruct C as [C|C];exact (proj1 C)).
   assert (E:(5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 4631*2^pK k<24000*(1021*256*1021*measured k (lastTurn k)))%Z \/ (24000*(1021*256*1021*measured k (lastTurn k))<4212*2^pK k /\ 11*2^pK k<=75*(1021*256*1021*measured k (lastTurn k)))%Z \/
     (4590*2^pK k<24000*(1021*256*1021*measured k (lastTurn k)) /\ 24000*(1021*256*1021*measured k (lastTurn k))<4614*2^pK k)%Z) by (destruct C as [C|C];[destruct C as (_ & [C|C]);[left;exact C|right;left;exact C]|right;right;exact (proj1 (proj2 C))]).
   clear C. destruct E as [C|[C|C]];[right;right;right;right;split;[exact M|left;exact C]|right;right;right;right;split;[exact M|right;left;exact C]|].
   destruct (clear_dec n (lastTurn k)) as [Cl|Cl].
   + left. left. apply stops_ok.
     apply (lin3xs8_grest.short_pass n0 z Kz Z1 P64 (mod4_of8 _ M)).
     * unfold lin3xs8_grest.shortBand. cbv zeta. fold n k. clear - C A0. lia.
     * exact Cl.
     * exact (gate_odd n z Kz M).
   + right;right;right;right. split;[exact M|right;right]. split;[|exact Cl].
     assert (W:forall lo hi,In (lo,hi) lin3xs8_window.windows -> ~lin3xs8_sharp.hBand lo hi k (lastTurn k)) by (intros lo hi I B;exact (Cl (lin3xs8_window.window_clear n (lastTurn k) K lo hi I B))).
     unfold lin3xs8_sharp.hBand in W. cbv zeta in W.
     pose proof (W _ _ (or_introl eq_refl)) as W1. pose proof (W _ _ (or_intror (or_introl eq_refl))) as W2. pose proof (W _ _ (or_intror (or_intror (or_introl eq_refl)))) as W3.
     pose proof (W _ _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as W4. pose proof (W _ _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as W5.
     pose proof (W _ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))) as W6. clear W.
     unfold sliver. fold k. clear - C W1 W2 W3 W4 W5 W6 A0. lia.
Qed.
