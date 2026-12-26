(* lin3ya8_z_xv1_cover: lin3xv1_cover over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_date lin3ya3_z_xs4_stop lin3ya3_z_xs4_more lin3ex4_pass lin3xu9_reg lin3ya8_z_xu9_reg lin3ya8_z_xu5_stop lin3ya8_z_xu6_stop lin3ya3_z_xs8_stop lin3xs8_band lin3xg0_rest lin3xs6_z_xg0_rest lin3xs6_z_xg0_room lin3w58_rest lin3w58_band lin3xs6_z_w59_bridge lin3w59_word lin3xs6_z_w59_word lin3xs8_sharp lin3xs8_grest lin3e111_conv lin3e707_token lin3e35_kap lin3e93_sweep lin3x05_shape lin3y03_num lin3e787_stop lin3e699_guard lin3e699_bound lin3e699_pin lin3e671_law lin3e83_law lin3w02_s16gen.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
From L3 Require Import lin3xv1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation onePass := lin3ya3_z_xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK.
Definition stops n z : Prop := exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.
Lemma stops_ok n z : stops n z -> StopOK n z (S (lastTurn (level n))).
Proof. intros (M & fr & qe & h & P & Sz). exact (lin3ya3_z_xs4_more.ok_one n z M fr qe h P Sz). Qed.
Definition StopAt n z : Prop := let k:=level n in let q:=lastTurn k in
 StopOK n z (S q) \/ (0<markS k /\ lin3xs8_band.fullFour k q /\ StopOK n z (S (S q))).
Theorem full_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xs8_band.fullFour k (lastTurn k) -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt W. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3xv1_date.root_before_stop k K) as Cq.
 destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J].
 - right. split;[exact J|]. split;[exact W|]. exact (lin3ya3_z_xs8_stop.ok_full n0 z Kz Z1 Rt W Cq J).
 - left. exact (lin3ya3_z_xs8_stop.ok_full_gone n0 z Kz Z1 P64 Rt W Cq (lin3x05_shape.root_big n z Kz) J).
Qed.
Ltac stop1 L := left;left;apply stops_ok;exact L.
Lemma drop_at n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> lin3xu9_reg.dropTwo k (lastTurn k) -> StopAt n z.
Proof. intros n k Kz Z1 [E|E] D;left;[exact (lin3ya8_z_xu9_reg.drop_stop_pinch n0 z Kz Z1 E D)|exact (lin3ya8_z_xu9_reg.drop_stop_fold n0 z Kz Z1 E D)]. Qed.
Theorem cover_two n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossTwo ->
 (2^pK k<=5*(1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_two k.
Proof.
 intros n k Kz Z1 P64 Rt St B2. pose proof (pow_pos k) as A0.
 destruct (Z_lt_le_dec (60*(1021*measured k (lastTurn k))) (13*2^pK k)) as [Hi|Lo].
 2:{ assert (Lo':(13*2^pK k<=60*1021*measured k (lastTurn k))%Z) by (clear - Lo;lia). stop1 (lin3ya8_z_xu6_stop.two_all n0 z Kz Z1 P64 Rt (conj St Lo')). }
 destruct (Z_lt_le_dec (4091*2^pK k) (19208*(1021*measured k (lastTurn k)))) as [L|L].
 2:{ left. apply (drop_at n0 z Kz Z1 Rt). split;[exact L|]. fold n k. clear - B2 A0. lia. }
 destruct Rt as [M|M];[right;exact (conj (conj Hi L) (or_introl M))|].
 destruct (Z_lt_le_dec (69000*2^pK k) (320320*(1021*measured k (lastTurn k)))) as [L1|L1];[right;exact (conj (conj Hi L) (or_intror (or_introl L1)))|].
 destruct (Z_lt_le_dec (14*(1021*measured k (lastTurn k))) (3*2^pK k)) as [L2|L2];[right;exact (conj (conj Hi L) (or_intror (or_intror L2)))|].
 stop1 (lin3ya3_z_xs4_more.late_stop_pass n0 z Kz Z1 M P64 St (conj L1 L2)).
Qed.
Theorem merge_two_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 (5*(1021*measured k (lastTurn k))<2^pK k /\ 2^pK k<=160*(1021*measured k (lastTurn k)))%Z -> StopAt n z.
Proof.
 intros n k Kz Z1 P64 Rt (B1 & B2). pose proof (pow_pos k) as P.
 assert (L:(19208*(1021*measured k (lastTurn k))<=4091*2^pK k)%Z) by (clear - B1 P;lia).
 destruct (lin3xu9_reg.full_or_drop k (lastTurn k) ltac:(clear - P64;lia) B2 L) as [F|F].
 - left. apply stops_ok. apply (lin3ya3_z_xs4_stop.stop_one n0 z lin3y03_num.Full Kz Z1 P64).
   + change (level (S n0)) with k. destruct Rt as [E|E];unfold lin3ex4_pass.stopR;rewrite E;reflexivity.
   + split;[exact F|]. change (level (S n0)) with k. clear - B1 P. lia.
 - exact (drop_at n0 z Kz Z1 Rt F).
Qed.
Theorem three_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossThree -> StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt St. apply stops_ok.
 destruct (Z_lt_le_dec (15*256*1021*measured k (lastTurn k)) (4*2^pK k)) as [L|L].
 - destruct Rt as [E|E];[exact (lin3ya3_z_xs4_more.strip_stop n0 z Kz Z1 E (conj St L))|exact (lin3ya3_z_xs4_more.fold_strip_stop n0 z Kz Z1 E (conj St L))].
 - apply (lin3ya3_z_xs4_stop.stop_one n0 z lin3y03_num.Three Kz Z1 P64).
   + change (level (S n0)) with k. destruct Rt as [E|E];unfold lin3ex4_pass.stopR;rewrite E;reflexivity.
   + split;[exact St|right;exact L].
Qed.
Theorem cover_four n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> chooseStop k (lastTurn k)=lin3e787_stop.CrossFour ->
 (2^pK k<=5*(1021*256*1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_four k.
Proof.
 intros n k Kz Z1 P64 Rt St B2.
 destruct (Z_lt_le_dec (60*(1021*256*1021*measured k (lastTurn k))) (13*2^pK k)) as [Hi|Lo];[right;exact (conj Hi B2)|].
 assert (Lo':(13*2^pK k<=60*256*1021*1021*measured k (lastTurn k))%Z) by (clear - Lo;lia). stop1 (lin3ya8_z_xu6_stop.four_all n0 z Kz Z1 P64 Rt (conj St Lo')).
Qed.
Lemma strip_law n : let k:=level n in let q:=lastTurn k in let P:=lin3e35_kap.PK k in let rest:=Z.of_nat (lin3w59_word.restOf n q) in 7<=k -> lin3xs8_sharp.hBand 459000 461400 k q ->
 lin3xs6_z_w59_word.collideAt n q \/ (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P<rest<44*lin3e93_sweep.p4 (2*P))%Z.
Proof.
 intros k q P rest K H. destruct (lin3xs8_sharp.sharp_rest n q 459000 461400 ltac:(lia) ltac:(lia) ltac:(lia) K H) as (M & B). cbv zeta in B. fold k in B. fold P rest in B.
 pose proof (lin3e111_conv.p4_pos (2*P)) as Xp. pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as Big.
 assert (P6:64<=P) by (unfold P,lin3e35_kap.PK;clear - Big;lia).
 assert (EX:lin3e93_sweep.p4 (2*P)=(4^Z.of_nat P*4^Z.of_nat P)%Z) by (rewrite lin3e93_sweep.p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 assert (Sm:(1000*Z.of_nat P<=lin3e93_sweep.p4 (2*P))%Z) by exact (poly_small P P6).
 destruct (Z_le_gt_dec (44*lin3e93_sweep.p4 (2*P)) rest) as [R|R].
 - left. intros G0 RP _. apply lin3xs6_z_xg0_room.collide_from_room;[lia|exact M| |exact RP]. assert (G:(44*(4^Z.of_nat P*4^Z.of_nat P)<=rest<=200*(4^Z.of_nat P*4^Z.of_nat P))%Z) by (rewrite <-EX;clear - R B Xp;lia). exact G.
 - destruct (Z_le_gt_dec rest (40*lin3e93_sweep.p4 (2*P)-20*Z.of_nat P)) as [T|T];[|right;clear - R T;lia].
   left. apply lin3xs6_z_w59_bridge.collide_at. fold k q P. apply (lin3w58_band.tight_of_rest P _ P6 M). right. fold rest. clear - T B Sm Xp. lia.
Qed.
Theorem cover_merge_four n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 (5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 2^pK k<=160*(1021*256*1021*measured k (lastTurn k)))%Z -> StopAt n z \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt (B1 & B2). assert (K:7<=k) by (clear - Kz;lia).
 destruct (Z_lt_le_dec (75*(1021*256*1021*measured k (lastTurn k))) (11*2^pK k)) as [Hi|Lo];[left;exact (full_all n0 z Kz Z1 P64 Rt (conj Hi B2))|].
 destruct (Nat.eq_dec (k mod 8) 2) as [M|M];[|right;left;exact (conj M (conj B1 Lo))].
 assert (Sw:lin3xg0_rest.gapFour k (lastTurn k) -> StopAt n z).
 { intro G. destruct (lin3xs6_z_xg0_rest.gap_facts n (lastTurn k) K G) as (_ & St & Bd & Co).
   left. apply stops_ok. exact (lin3ya3_z_xs4_more.switch_pass n0 z Kz Z1 P64 (mod4_of8 _ M) St Bd Co (gate_odd n z Kz M)). }
 unfold lin3xg0_rest.gapFour,lin3w58_rest.tightFour,lin3xg0_rest.roomFour in Sw. cbv zeta in Sw.
 set (w:=(1021*256*1021*measured k (lastTurn k))%Z) in *.
 destruct (Z_lt_le_dec (4631*2^pK k) (24000*w)) as [L1|L1];[right;right;left;split;[exact M|left;exact (conj B1 L1)]|].
 destruct (Z_le_gt_dec (4614*2^pK k) (24000*w)) as [L2|L2];[left;exact (Sw (or_introl (conj L2 L1)))|].
 destruct (Z_lt_le_dec (4590*2^pK k) (24000*w)) as [L3|L3];[|].
 { assert (H:lin3xs8_sharp.hBand 459000 461400 k (lastTurn k)) by (pose proof L3 as L3';pose proof L2 as L2';unfold w in L3',L2';unfold lin3xs8_sharp.hBand;cbv zeta;clear - L3' L2';lia).
   destruct (strip_law n K H) as [Co|G];[|right;right;right;split;[exact M|split;[split;[exact L3|exact (Z.gt_lt _ _ L2)]|exact G]]].
   left. left. apply stops_ok. pose proof (lin3xs8_sharp.hband_short 459000 461400 k (lastTurn k) ltac:(lia) ltac:(lia) H) as Sb.
   exact (lin3ya3_z_xs4_more.switch_pass n0 z Kz Z1 P64 (mod4_of8 _ M) (lin3xs8_grest.short_stop _ _ Sb) (strip_band _ K Sb) Co (gate_odd n z Kz M)). }
 destruct (Z_le_gt_dec (4212*2^pK k) (24000*w)) as [L4|L4];[left;exact (Sw (or_intror (conj L4 L3)))|].
 right;right;left;split;[exact M|right;split;[clear - L4;lia|exact Lo]].
Qed.
Theorem stop_cover n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopAt n z \/ GAP_two k \/ GAP_four k \/ GAP_merge_four k \/ GAP_merge_four_odd k \/ GAP_rest n.
Proof.
 intros n k Kz Z1 P64 Rt. assert (K:7<=k) by (clear - Kz;lia).
 destruct (lin3e699_bound.turn_spec k K) as (_ & Top & _). unfold lin3e699_guard.turnsOK in Top. apply Z.ltb_ge in Top. rewrite lin3w02_s16gen.charge_measured in Top.
 pose proof (cover_two n0 z Kz Z1 P64 Rt) as C2. pose proof (merge_two_all n0 z Kz Z1 P64 Rt) as M2. pose proof (cover_four n0 z Kz Z1 P64 Rt) as C4. pose proof (cover_merge_four n0 z Kz Z1 P64 Rt) as M4.
 pose proof (lin3ya8_z_xu5_stop.one_whole_stop n0 z Kz Z1 P64 Rt) as C1. pose proof (three_all n0 z Kz Z1 P64 Rt) as C3.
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
