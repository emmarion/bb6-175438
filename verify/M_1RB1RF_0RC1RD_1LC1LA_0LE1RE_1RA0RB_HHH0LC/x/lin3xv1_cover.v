From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_date lin3xs4_stop lin3xs4_more lin3ex4_pass lin3xu9_reg lin3xu5_stop lin3xu6_stop lin3xs8_stop lin3xs8_band lin3xt4_reg lin3xe0_site lin3xg0_rest lin3xg0_room lin3w58_rest lin3w58_band lin3w59_bridge lin3w59_word lin3w59_read lin3w60_band lin3xs8_sharp lin3xs8_grest lin3e111_conv lin3e707_token lin3e35_kap lin3e93_sweep lin3w60_step lin3x05_shape lin3x92_cap lin3f68_mark lin3i08_join lin3v04_band lin3v08_fold lin3v14_cross lin3v16_modes lin3xm8_stop lin3xp0_stop lin3y03_num lin3e787_stop lin3e699_guard lin3e699_bound lin3e699_pin lin3e659_bound lin3e573_order lin3e504_hist lin3e671_law lin3e705_end lin3e705_gate lin3e83_law lin3e9_unit lin3w02_s16gen lin3w48_c_w16_fold.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv1_cover (stage lin3xv1, COVER-STOP; docs/OPEN.md step C1, stop coordinate, routes pinch and fold).
   stop_cover: at every level n = S n0, k = level n = z+7, z >= 1, 64 <= pK k, k mod 4 = 2 or 3, the stop is read by a proved law (StopOK, at the visit count the machine has) or the exact integers
     A = 2^pK k,  y = measured k (lastTurn k)     lie in one of the named gaps.  No premise says which case occurs; no level cap, no number width.
   In the text R is A over the multiple of y that belongs to the stop mode: 1021 y at CrossTwo and MergeTwo, 256*1021^2 y at CrossFour, 256*1021^2 y at MergeFour.
   Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK.
Section Gaps.
Variable k : nat.
Local Notation A := (2^pK k)%Z.
Local Notation x := (1021*measured k (lastTurn k))%Z.
Local Notation w := (1021*256*1021*measured k (lastTurn k))%Z.
(* CrossTwo, 60/13 < R < 19208/4091 (4.61538 .. 4.69519: the lean unit does not fit the six-gap, the cascade law starts above); on the fold the late law 320320/69000 <= R <= 14/3 (4.64232 .. 4.66667) lies inside and is taken out *)
Definition GAP_two : Prop := (60*x<13*A /\ 4091*A<19208*x)%Z /\ (k mod 4=2 \/ (69000*A<320320*x)%Z \/ (14*x<3*A)%Z).
(* CrossFour, 60/13 < R <= 5 *)
Definition GAP_four : Prop := (60*w<13*A /\ A<=5*w)%Z.
(* MergeFour, 5 < R <= 75/11: fold, and pinch with k = 6 mod 8 (even turns) *)
Definition GAP_merge_four : Prop := k mod 8<>2 /\ (5*w<A /\ 11*A<=75*w)%Z.
(* MergeFour, pinch with k = 2 mod 8 (odd turns): 5 < R < 24000/4631;  24000/4212 < R <= 75/11 *)
Definition GAP_merge_four_odd : Prop := k mod 8=2 /\
 ((5*w<A /\ 4631*A<24000*w) \/ (24000*w<4212*A /\ 11*A<=75*w))%Z.
End Gaps.
(* MergeFour, pinch with k = 2 mod 8: the strip between the tight law (lin3w58_tight.tightB, the room for the short word at most 40 X^2 - 20 PK) and the room law (lin3xg0_room.collide_from_room, at least 44 X^2),
   stated in the quantity both laws read, rest = lin3w59_word.restOf n q, X = 4^PK.  It lies inside 24000/4614 < R < 24000/4590 (5.2016 .. 5.2288). *)
Definition GAP_rest (n:nat) : Prop := let k:=level n in let q:=lastTurn k in let P:=lin3e35_kap.PK k in let rest:=Z.of_nat (lin3w59_word.restOf n q) in
 k mod 8=2 /\ (4590*2^pK k<24000*(1021*256*1021*measured k q) /\ 24000*(1021*256*1021*measured k q)<4614*2^pK k)%Z /\
 (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P<rest<44*lin3e93_sweep.p4 (2*P))%Z.
Lemma pow_pos k : (0<2^pK k)%Z.
Proof. exact (lin3xv1_date.pow_pos k). Qed.
Definition stops n z : Prop := exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.
Lemma stops_ok n z : stops n z -> StopOK n z (S (lastTurn (level n))).
Proof. intros (M & fr & qe & h & P & Sz). exact (lin3xs4_more.ok_one n z M fr qe h P Sz). Qed.
(* what the machine's visit count is: S q, or S (S q) at a lifted stop whose marker 0 is still there one turn later *)
Definition markS (k:nat) : nat := lin3e659_bound.wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)).
Definition StopAt n z : Prop := let k:=level n in let q:=lastTurn k in
 StopOK n z (S q) \/ (0<markS k /\ lin3xs8_band.fullFour k q /\ StopOK n z (S (S q))).
(* the marker is there or its value is above AP: no strip between ok_full and ok_full_gone *)
Lemma mark_split k : 1<=lastTurn k -> 0<markS k \/
 (lin3e9_unit.AP (upperP k)<lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)) 0)%Z.
Proof.
 intro Q. destruct (Z_lt_le_dec (lin3e9_unit.AP (upperP k)) (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)) 0)) as [H|H];[right;exact H|left].
 unfold markS. apply lin3f68_mark.marker_pos;[|rewrite (lin3i08_join.root_scale k);exact H].
 apply Nat.div_str_pos. lia.
Qed.
(* MergeFour, 75/11 < R <= 160, whole, with no premise on the root or on the rows *)
Theorem full_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xs8_band.fullFour k (lastTurn k) -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt W. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3xv1_date.root_before_stop k K) as Cq.
 destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J].
 - right. split;[exact J|]. split;[exact W|]. exact (lin3xs8_stop.ok_full n0 z Kz Z1 Rt W Cq J).
 - left. exact (lin3xs8_stop.ok_full_gone n0 z Kz Z1 P64 Rt W Cq (lin3x05_shape.root_big n z Kz) J).
Qed.
(* odd turns at the four-gap: k = 2 mod 8 *)
Lemma gate_odd n z : level n=z+7 -> level n mod 8=2 -> Nat.even (lin3e705_end.turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n))))=false.
Proof.
 intros Kz M. pose proof (lin3xt4_reg.turns_odd n M ltac:(lia)) as O. pose proof (lin3w60_step.uS_four n z Kz) as U4. unfold lin3w60_step.uS in U4.
 assert (E:lin3v16_modes.uOne n=lin3e705_end.turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n)))+2*2).
 { unfold lin3v16_modes.uOne,lin3e705_end.turnsLeft,lin3e705_gate.tailPairs in *. clear - U4.
   generalize dependent (lin3e137_cnt.cntA (S n) false). generalize (lin3e705_end.leftCount (S n)) (lastTurn (level n)). intros a b c U4.
   set (X:=c-2*(18+4*S b)-a) in *. pose proof (Nat.div_mod_eq X 2) as D1.
   assert (E2:c-2*(18+4*b)-a=X+4*2) by (unfold X;clear - U4 D1;lia).
   rewrite E2,Nat.div_add by discriminate. reflexivity. }
 rewrite E,Nat.even_add in O. destruct (Nat.even (lin3e705_end.turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n)))));[discriminate O|reflexivity].
Qed.
Lemma mod4_of8 k : k mod 8=2 -> k mod 4=2.
Proof. intro M. pose proof (Nat.div_mod_eq k 8) as D. pose proof (Nat.div_mod_eq k 4) as F. pose proof (Nat.mod_upper_bound k 4 ltac:(lia)). lia. Qed.
Ltac stop1 L := left;left;apply stops_ok;exact L.
Lemma drop_at n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> lin3xu9_reg.dropTwo k (lastTurn k) -> StopAt n z.
Proof. intros n k Kz Z1 [E|E] D;left;[exact (lin3xu9_reg.drop_stop_pinch n0 z Kz Z1 E D)|exact (lin3xu9_reg.drop_stop_fold n0 z Kz Z1 E D)]. Qed.
Theorem cover_two n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossTwo ->
 (2^pK k<=5*(1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_two k.
Proof.
 intros n k Kz Z1 P64 Rt St B2. pose proof (pow_pos k) as A0.
 destruct (Z_lt_le_dec (60*(1021*measured k (lastTurn k))) (13*2^pK k)) as [Hi|Lo].
 2:{ assert (Lo':(13*2^pK k<=60*1021*measured k (lastTurn k))%Z) by (clear - Lo;lia). stop1 (lin3xu6_stop.two_all n0 z Kz Z1 P64 Rt (conj St Lo')). }
 destruct (Z_lt_le_dec (4091*2^pK k) (19208*(1021*measured k (lastTurn k)))) as [L|L].
 2:{ left. apply (drop_at n0 z Kz Z1 Rt). split;[exact L|]. fold n k. clear - B2 A0. lia. }
 destruct Rt as [M|M];[right;exact (conj (conj Hi L) (or_introl M))|].
 destruct (Z_lt_le_dec (69000*2^pK k) (320320*(1021*measured k (lastTurn k)))) as [L1|L1];[right;exact (conj (conj Hi L) (or_intror (or_introl L1)))|].
 destruct (Z_lt_le_dec (14*(1021*measured k (lastTurn k))) (3*2^pK k)) as [L2|L2];[right;exact (conj (conj Hi L) (or_intror (or_intror L2)))|].
 stop1 (lin3xs4_more.late_stop_pass n0 z Kz Z1 M P64 St (conj L1 L2)).
Qed.
(* MergeTwo, 5 < R <= 160: whole, no gap *)
Theorem merge_two_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 (5*(1021*measured k (lastTurn k))<2^pK k /\ 2^pK k<=160*(1021*measured k (lastTurn k)))%Z -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt (B1 & B2). pose proof (pow_pos k) as P.
 assert (L:(19208*(1021*measured k (lastTurn k))<=4091*2^pK k)%Z) by (clear - B1 P;lia).
 destruct (lin3xu9_reg.full_or_drop k (lastTurn k) ltac:(clear - P64;lia) B2 L) as [F|F].
 - left. apply stops_ok. apply (lin3xs4_stop.stop_one n0 z lin3y03_num.Full Kz Z1 P64).
   + change (level (S n0)) with k. destruct Rt as [E|E];unfold lin3ex4_pass.stopR;rewrite E;reflexivity.
   + split;[exact F|]. change (level (S n0)) with k. clear - B1 P. lia.
 - exact (drop_at n0 z Kz Z1 Rt F).
Qed.
(* CrossThree, R <= 5: whole, no gap *)
Theorem three_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossThree -> StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt St. apply stops_ok.
 destruct (Z_lt_le_dec (15*256*1021*measured k (lastTurn k)) (4*2^pK k)) as [L|L].
 - destruct Rt as [E|E];[exact (lin3xs4_more.strip_stop n0 z Kz Z1 E (conj St L))|exact (lin3xs4_more.fold_strip_stop n0 z Kz Z1 E (conj St L))].
 - apply (lin3xs4_stop.stop_one n0 z lin3y03_num.Three Kz Z1 P64).
   + change (level (S n0)) with k. destruct Rt as [E|E];unfold lin3ex4_pass.stopR;rewrite E;reflexivity.
   + split;[exact St|right;exact L].
Qed.
Theorem cover_four n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossFour ->
 (2^pK k<=5*(1021*256*1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_four k.
Proof.
 intros n k Kz Z1 P64 Rt St B2.
 destruct (Z_lt_le_dec (60*(1021*256*1021*measured k (lastTurn k))) (13*2^pK k)) as [Hi|Lo];[right;exact (conj Hi B2)|].
 assert (Lo':(13*2^pK k<=60*256*1021*1021*measured k (lastTurn k))%Z) by (clear - Lo;lia). stop1 (lin3xu6_stop.four_all n0 z Kz Z1 P64 Rt (conj St Lo')).
Qed.
(* the two laws of the short word, called on the room itself *)
Lemma poly_small P : 64<=P -> (1000*Z.of_nat P<=lin3e93_sweep.p4 (2*P))%Z.
Proof.
 intro H. rewrite lin3e93_sweep.p4_eq. replace (Z.of_nat (2*P)) with (2*Z.of_nat P)%Z by lia. rewrite Z.pow_mul_r by lia. change (4^2)%Z with 16%Z.
 induction H as [|m H IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma strip_band k : 7<=k -> lin3xs8_grest.shortBand k (lastTurn k) -> lin3w59_read.switchBand k (lastTurn k).
Proof. intros K H. apply (lin3w60_band.switch_band k K). unfold lin3w60_band.switchFour. cbv zeta. unfold lin3xs8_grest.shortBand in H. cbv zeta in H. pose proof (pow_pos k) as P. clear - H P. lia. Qed.
Lemma strip_law n : let k:=level n in let q:=lastTurn k in let P:=lin3e35_kap.PK k in let rest:=Z.of_nat (lin3w59_word.restOf n q) in 7<=k -> lin3xs8_sharp.hBand 459000 461400 k q ->
 lin3w59_word.collideAt n q \/ (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P<rest<44*lin3e93_sweep.p4 (2*P))%Z.
Proof.
 intros k q P rest K H. destruct (lin3xs8_sharp.sharp_rest n q 459000 461400 ltac:(lia) ltac:(lia) ltac:(lia) K H) as (M & B). cbv zeta in B. fold k in B. fold P rest in B.
 pose proof (lin3e111_conv.p4_pos (2*P)) as Xp. pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as Big.
 assert (P6:64<=P) by (unfold P,lin3e35_kap.PK;clear - Big;lia).
 assert (EX:lin3e93_sweep.p4 (2*P)=(4^Z.of_nat P*4^Z.of_nat P)%Z) by (rewrite lin3e93_sweep.p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 assert (Sm:(1000*Z.of_nat P<=lin3e93_sweep.p4 (2*P))%Z) by exact (poly_small P P6).
 destruct (Z_le_gt_dec (44*lin3e93_sweep.p4 (2*P)) rest) as [R|R].
 - left. intros G0 RP _. apply lin3xg0_room.collide_from_room;[lia|exact M| |exact RP]. assert (G:(44*(4^Z.of_nat P*4^Z.of_nat P)<=rest<=200*(4^Z.of_nat P*4^Z.of_nat P))%Z) by (rewrite <-EX;clear - R B Xp;lia). exact G.
 - destruct (Z_le_gt_dec rest (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P)) as [T|T];[|right;clear - R T;lia].
   left. apply lin3w59_bridge.collide_at. fold k q P. apply (lin3w58_band.tight_of_rest P _ P6 M). right. fold rest. clear - T B Sm Xp. lia.
Qed.
Theorem cover_merge_four n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 (5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 2^pK k<=160*(1021*256*1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt (B1 & B2). assert (K:7<=k) by (clear - Kz;lia).
 destruct (Z_lt_le_dec (75*(1021*256*1021*measured k (lastTurn k))) (11*2^pK k)) as [Hi|Lo];[left;exact (full_all n0 z Kz Z1 P64 Rt (conj Hi B2))|].
 destruct (Nat.eq_dec (k mod 8) 2) as [M|M];[|right;left;exact (conj M (conj B1 Lo))].
 assert (Sw:lin3xg0_rest.gapFour k (lastTurn k) -> StopAt n z).
 { intro G. destruct (lin3xg0_rest.gap_facts n (lastTurn k) K G) as (_ & St & Bd & Co).
   left. apply stops_ok. exact (lin3xs4_more.switch_pass n0 z Kz Z1 P64 (mod4_of8 _ M) St Bd Co (gate_odd n z Kz M)). }
 unfold lin3xg0_rest.gapFour,lin3w58_rest.tightFour,lin3xg0_rest.roomFour in Sw. cbv zeta in Sw.
 set (w:=(1021*256*1021*measured k (lastTurn k))%Z) in *.
 destruct (Z_lt_le_dec (4631*2^pK k) (24000*w)) as [L1|L1];[right;right;left;split;[exact M|left;exact (conj B1 L1)]|].
 destruct (Z_le_gt_dec (4614*2^pK k) (24000*w)) as [L2|L2];[left;exact (Sw (or_introl (conj L2 L1)))|].
 destruct (Z_lt_le_dec (4590*2^pK k) (24000*w)) as [L3|L3];[|].
 { assert (H:lin3xs8_sharp.hBand 459000 461400 k (lastTurn k)) by (pose proof L3 as L3';pose proof L2 as L2';unfold w in L3',L2';unfold lin3xs8_sharp.hBand;cbv zeta;clear - L3' L2';lia).
   destruct (strip_law n K H) as [Co|G];[|right;right;right;split;[exact M|split;[split;[exact L3|exact (Z.gt_lt _ _ L2)]|exact G]]].
   left. left. apply stops_ok. pose proof (lin3xs8_sharp.hband_short 459000 461400 k (lastTurn k) ltac:(lia) ltac:(lia) H) as Sb.
   exact (lin3xs4_more.switch_pass n0 z Kz Z1 P64 (mod4_of8 _ M) (lin3xs8_grest.short_stop _ _ Sb) (strip_band _ K Sb) Co (gate_odd n z Kz M)). }
 destruct (Z_le_gt_dec (4212*2^pK k) (24000*w)) as [L4|L4];[left;exact (Sw (or_intror (conj L4 L3)))|].
 right;right;left;split;[exact M|right;split;[clear - L4;lia|exact Lo]].
Qed.
(* THE COVER, stop coordinate, pinch and fold *)
Theorem stop_cover n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. assert (K:7<=k) by (clear - Kz;lia).
 destruct (lin3e699_bound.turn_spec k K) as (_ & Top & _). unfold lin3e699_guard.turnsOK in Top. apply Z.ltb_ge in Top. rewrite lin3w02_s16gen.charge_measured in Top.
 pose proof (cover_two n0 z Kz Z1 P64 Rt) as C2. pose proof (merge_two_all n0 z Kz Z1 P64 Rt) as M2. pose proof (cover_four n0 z Kz Z1 P64 Rt) as C4. pose proof (cover_merge_four n0 z Kz Z1 P64 Rt) as M4.
 pose proof (lin3xu5_stop.one_whole_stop n0 z Kz Z1 P64 Rt) as C1. pose proof (three_all n0 z Kz Z1 P64 Rt) as C3.
 cbv zeta in C1,C2,C3,C4,M2,M4. fold n k in C1,C2,C3,C4,M2,M4.
 unfold lin3e787_stop.chooseStop in C1,C2,C3,C4. cbv zeta in C1,C2,C3,C4. set (y:=measured k (lastTurn k)) in *.
 destruct (Z.leb_spec (2^pK k) (5*y)) as [E1|E1];[left;left;exact (C1 eq_refl)|].
 destruct (Z.leb_spec (2^pK k) (5*1021*y)) as [E2|E2].
 { destruct (C2 eq_refl ltac:(clear - E2;lia)) as [H|H];tauto. }
 destruct (Z.leb_spec (2^pK k) (160*1021*y)) as [E3|E3].
 { left. apply M2. clear - E2 E3. lia. }
 destruct (Z.leb_spec (2^pK k) (5*256*1021*y)) as [E4|E4];[left;left;exact (C3 eq_refl)|].
 destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*y)) as [E5|E5].
 { destruct (C4 eq_refl ltac:(clear - E5;lia)) as [H|H];tauto. }
 destruct (M4 ltac:(clear - E5 Top;lia)) as [H|[H|[H|H]]];tauto.
Qed.
