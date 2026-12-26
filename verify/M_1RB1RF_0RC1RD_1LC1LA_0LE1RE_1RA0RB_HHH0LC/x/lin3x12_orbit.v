From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e270_range lin3e27_geo lin3e318_three lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e584_row lin3e636_ports lin3e648_wide lin3e658_general lin3e695_drop lin3e695_line lin3e9_inv lin3f27_fold lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h42_rect lin3h53_stack lin3h78_wide lin3h85_turn lin3h87_two lin3i25_sizes lin3i27_grow lin3i31_tower lin3i34_ten lin3i35_chain lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3w09_cut lin3w09_rect lin3w09_root lin3x03_calls lin3x03_cert lin3x03_v_i35_ten lin3x11_root lin3x12_rows.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e221_loop lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation callG := lin3i36_line.callG.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rapid := lin3e318_three.rapid.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Unset Lia Cache.
Unset Nia Cache.
Local Notation ldat := lin3e41_tow.ldat.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation ka := (level 17).
Local Notation d2 := (lin3e41_fin.d3K (level 17) 29 29 0).
Local Notation ds := (dscG (level 17)).
Local Notation bT := (lin3i27_grow.baseT 17 d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level 17) 0).
Local Notation m21 := lin3x11_root.m21.
Local Notation Hf := lin3x12_rows.Hf.
Local Notation qf := lin3x12_rows.qf.
Local Notation Mf := lin3x12_rows.Mf.
Local Notation dt := lin3x12_rows.dt.
Local Notation h2x := lin3x12_rows.h2x.
Local Opaque lin3x11_root.m21.
Notation lc21 := [(ds 0,bT 0,13*4^15-3);(ds 1,bT 1,13*4^14-3);(ds 2,bT 2,13*4^13-3);(ds 3,bT 3,13*4^12-3);(ds 4,bT 4,13*4^11-3);(ds 5,bT 5,13*4^10-3);
 (ds 6,bT 6,13*4^9-3);(ds 7,bT 7,13*4^8-3)].
Notation lt21 := [(ds 8,bT 8,13*4^7-3);(ds 9,bT 9,13*4^6-3);(ds 10,bT 10,13*4^5-3);(ds 11,bT 11,13*4^4-3);(ds 12,bT 12,13*4^3-3);(ds 13,bT 13,13*4^2-3);
 (ds 14,bT 14,13*4^1-3);(ds 15,bT 15,13*4^0-3)].
Notation qs21 := [1;1;1;1;1;1;2;0].
Definition cutRow21 (j:nat) : lin3f27_fold.rowD := (ds j,bT j,thirdDate (Hf j)+qf j,Mf j,cutFields (ds j) (bT j) (Hf j) (qf j)).
Fixpoint rowsC (i c:nat) : list (ldat*Z) := match c with O => [] | S c' => (ds i,bT i)::rowsC (S i) c' end.
Fixpoint wordC (i c:nat) : list lin3f27_fold.rowD := match c with O => [] | S c' => cutRow21 i::wordC (S i) c' end.
Definition ws21 : list lin3f27_fold.rowD := (d2,amK,thirdDate h2x+2,m21,cutFields d2 amK h2x 2)::wordC 0 8.
Lemma K21 : 9<=ka<=26. Proof. unfold level. lia. Qed.
Lemma facts21 j : j<=7 -> dlam (ds j)=lamT (S (S j)) /\ rapid (ds j) /\ linedUp (ds j) /\ compatible (ds j) /\ dh (ds j)<=60.
Proof.
 intro H. destruct j as [|z].
 - split;[reflexivity|]. split;[exact (lin3h78_wide.rapid_e4 ka 0 ltac:(unfold level;lia))|].
   split;[exact (lin3h85_turn.lined_e4 ka 0 ltac:(unfold level;lia))|].
   split;[exact (lin3h85_turn.compatible_e4 ka 0 ltac:(unfold level;lia))|]. change (dh (ds 0)) with (ka+9). unfold level. lia.
 - assert (E:ds (S z)=profile ka z).
   { do 7 (destruct z as [|z];[reflexivity|]). exfalso. lia. }
   rewrite E. split;[reflexivity|].
   destruct (lin3e658_general.broad_profile ka z ltac:(unfold level;lia) ltac:(unfold level;lia)) as (_ & Ra & _).
   split;[exact Ra|]. split;[exact (lin3e695_line.profiles_lined ka z ltac:(unfold level;lia) ltac:(unfold level;lia))|].
   split;[exact (proj2 (proj2 (lin3e648_wide.profiles ka z ltac:(unfold level;lia) ltac:(unfold level;lia))))|].
   change (dh (profile ka z)) with (lin3e270_range.span ka (lin3e584_row.rowIndex z)).
   unfold lin3e270_range.span,lin3e584_row.rowIndex,level. lia.
Qed.
Lemma size21 j : j<=30 -> Pnx (dP (ds j))=dP (ds (S j)).
Proof. intro H. exact (eq_sym (proj1 (lin3x03_v_i35_ten.dsc_chain ka j K21 H))). Qed.
Lemma link21 j i : j<=30 -> childClock (ds j) (bT j) i=rowIn (ds (S j)) (bT (S j)) i.
Proof. intro H. symmetry. exact (lin3i35_chain.clock_link (ds j) (ds (S j)) (bT j) i (lin3x03_v_i35_ten.dsc_chain ka j K21 H)). Qed.
Lemma chain21 : lin3e41_tow.ChD d2 (ds 0).
Proof. exact (lin3e41_fin.ch34_K ka 29 29 0 (ka+9) (S (ka+9)) 0 ltac:(unfold level;lia)). Qed.
Lemma two21 i : childClock d2 amK i=rowIn (ds 0) (bT 0) i.
Proof. symmetry. exact (lin3i35_chain.clock_link d2 (ds 0) amK i chain21). Qed.
Lemma compatible21 : compatible d2.
Proof.
 split;[exact (lin3e579_speed.scale_even 1)|].
 assert (R:(0<=dc d2<mZ (dh d2))%Z).
 { change (dc d2) with (lin3e40_l3.c3h ka). change (dh d2) with (ka+7). vm_compute. split;[discriminate|reflexivity]. }
 split;[exact R|].
 unfold lin3e573_order.capital,lin3e27_geo.vL. change (dlam d2) with (lamT 1). change (dkap d2) with (kapT ka 1).
 change (dc d2) with (lin3e40_l3.c3h ka). change (dh d2) with (ka+7).
 rewrite Z.add_comm. exact (lin3e41_fin.hres3_T ka ltac:(unfold level;lia)).
Qed.
Lemma below21 : Pnx (upperP ka)=dP d2.
Proof. exact (eq_sym (lin3h87_two.e2_next ka)). Qed.
Lemma speed_one i : 1<=lin3e579_speed.speed i.
Proof. unfold lin3e579_speed.speed. pose proof (Nat.pow_nonzero 2 i). lia. Qed.
Lemma age21 d i h q : dh d<=60 -> 100<=h -> S (dh d)<=lin3e579_speed.speed i*((thirdDate h+q)-(thirdDate h+q)/2).
Proof.
 intros H Hh. pose proof (speed_one i) as S1. unfold thirdDate.
 pose proof (Nat.div_mod_eq (9+4*h+q) 2) as E. pose proof (Nat.mod_upper_bound (9+4*h+q) 2 ltac:(lia)) as F.
 revert S1 E F. generalize ((9+4*h+q)/2) ((9+4*h+q) mod 2) (lin3e579_speed.speed i). clear - H Hh. intros a b s S1 E F.
 apply (Nat.le_trans _ (1*(9+4*h+q-a)));[lia|]. apply Nat.mul_le_mono_r. exact S1.
Qed.
Lemma lim21 : forall Q, Q<=4*m21+11 -> RLt ka Q.
Proof. intros Q H. apply lin3x11_root.limit21. revert H. generalize m21. clear. intros. lia. Qed.
Lemma room21 : forall Q, Q<=4*m21+11 -> lin3h05_origin.roomAtO true 17 Q.
Proof. intros Q H. apply lin3x11_root.room21. revert H. generalize m21. clear. intros. lia. Qed.
Lemma call21 v : v<m21 -> callG 17 v=rowIn d2 amK v.
Proof.
 intro H. refine (lin3i37_inst.call_input ka 29 29 0 v ltac:(clear;unfold level;lia) (lim21 (4*S (S v)+3) _)).
 revert H. generalize m21. clear. intros M H. lia.
Qed.
Lemma rect21 j : j<=15 -> lin3h42_rect.rowRect (ds j) (lin3x12_rows.rowW j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 17 d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Proof. exact (lin3x12_rows.rects21 j). Qed.
Lemma base21 j : childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 17 d2 ds j) 0=bT j.
Proof. exact (eq_sym (lin3i27_grow.baseT_low 17 d2 ds j)). Qed.
Lemma quota21 j : qf j<=3.
Proof. do 16 (destruct j as [|j];[cbn;repeat constructor|]). cbn. repeat constructor. Qed.
Lemma late21 j : j<=7 -> 100<=Hf j /\ thirdDate (Hf j)+qf j<Mf j.
Proof.
 intro J. pose proof (lin3x12_rows.tv j ltac:(lia)) as T. pose proof (lin3x12_rows.mv j ltac:(lia)) as M. pose proof (lin3x12_rows.hv j) as H.
 change (dt j) with (thirdDate (Hf j)+qf j) in T. revert T M H. generalize (thirdDate (Hf j)+qf j) (Mf j) (Hf j). intros a b c.
 do 8 (destruct j as [|j];[cbn [lin3x12_rows.tz lin3x12_rows.mz lin3x12_rows.hz];clear;intros;lia|]). exfalso. clear - J. lia.
Qed.
Lemma cutsC c : forall i P g, i+c=8 -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> cutsL P g (rowsC i c) (Mf 8) (Mf i) (Mf i) (wordC i c).
Proof.
 induction c as [|c IH];intros i P g Ei EP Eg.
 - assert (i=8) by lia. subst i. apply lin3w09_cut.cl_nil. apply le_n.
 - assert (J:i<=7) by lia. destruct (late21 i J) as [Big Lt]. destruct (facts21 i J) as (L & Ra & Li & Co & Dh).
   exact (lin3w09_rect.ck_paidL P g (ds i) (bT i) _ _ _ _ (rowsC (S i) c) (Mf 8) (Hf i) (Mf i) (Mf i) (S (S i)) (qf i) (wordC (S i) c)
    (rect21 i ltac:(lia)) (base21 i) EP (fun v _=>Eg v) (IH (S i) _ _ ltac:(lia) (size21 i ltac:(lia)) (fun v=>link21 i v ltac:(lia))) (quota21 i) (le_n _) (le_n _)
    L Ra Li Co (age21 _ _ _ _ Dh Big) (lin3x12_rows.tolls21 i J) Lt (le_n _)).
Qed.
Lemma two_late : 100<=h2x /\ thirdDate h2x+2<m21.
Proof.
 pose proof lin3x12_rows.h2v as H. pose proof lin3x11_root.m21_val as M. unfold thirdDate. revert H M. generalize h2x m21. clear. intros. lia.
Qed.
Lemma cutsL21 : cutsL (Pnx (upperP ka)) (callG 17) ((d2,amK)::rowsC 0 8) (Hf 7) m21 m21 ws21.
Proof.
 destruct two_late as [Big Lt]. assert (Dh:dh d2<=60) by (change (dh d2) with (ka+7);unfold level;clear;lia).
 exact (lin3w09_rect.ck_paidL _ _ d2 amK _ _ _ _ (rowsC 0 8) (Hf 7) h2x m21 m21 1 2 (wordC 0 8)
  lin3x12_rows.rect_two21d eq_refl below21 call21 (cutsC 8 0 _ _ eq_refl (eq_sym (proj1 chain21)) two21) ltac:(clear;lia) (le_n _) (le_n _)
  eq_refl (lin3e318_three.middle_rapid ka 29 29 0 ltac:(clear;unfold level;lia)) (lin3i37_inst.lined_d3 ka 29 29 0 ltac:(clear;unfold level;lia)) compatible21
  (age21 d2 1 _ _ Dh Big) lin3x12_rows.toll_two21 Lt (le_n _)).
Qed.
Lemma towerC c : forall i P g, i+c=8 -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> 1<=c ->
 towerV (rowsC i c) P g (Mf i) (Pnx (dP (ds 7))) (childClock (ds 7) (bT 7)) (Mf 8).
Proof.
 induction c as [|c IH];intros i P g Ei EP Eg C1;[exfalso;lia|].
 assert (J:i<=7) by lia. destruct (late21 i J) as [Big Lt].
 apply (lin3i37_inst.tv_rect' (ds i) (bT i) _ _ _ _ _ _ _ (Mf i) (Hf i) _ _ _ (rect21 i ltac:(lia)) (base21 i) EP (fun v _=>Eg v));
  [clear - Lt;lia|clear;lia|clear;lia|].
 destruct c as [|c].
 - assert (i=7) by lia. subst i. apply lin3i36_visit.tv_nil. apply le_n.
 - exact (IH (S i) _ _ ltac:(lia) (size21 i ltac:(lia)) (fun v=>link21 i v ltac:(lia)) ltac:(lia)).
Qed.
Lemma tower21 : towerV ((d2,amK)::rowsC 0 8) (Pnx (upperP ka)) (callG 17) m21 (Pnx (dP (ds 7))) (childClock (ds 7) (bT 7)) (Hf 7).
Proof.
 destruct two_late as [Big Lt].
 apply (lin3i37_inst.tv_rect' d2 amK _ _ _ _ _ _ _ m21 h2x _ _ _ lin3x12_rows.rect_two21d eq_refl below21 call21);
  [clear - Lt;lia|unfold lin3x12_rows.U2;clear;lia|unfold lin3x12_rows.K2;clear;lia|].
 exact (towerC 8 0 _ _ eq_refl (eq_sym (proj1 chain21)) two21 ltac:(clear;lia)).
Qed.
Lemma visits_same P g m (A B:lin3e636_ports.visitState) : (forall R u z c,A R u z c <-> B R u z c) -> visitsV P g m A -> visitsV P g m B.
Proof.
 intros E (F & L & W). split;[|split].
 - intros R j z c T w H Eq. apply E. exact (F _ _ _ _ _ _ (proj2 (E _ _ _ _) H) Eq).
 - intros R j t c q a p w H1 H2 H Act. destruct (L R j t c q a p w H1 H2 (proj2 (E _ _ _ _) H) Act) as (dst & Run & End). exists dst. split;[exact Run|]. apply E. exact End.
 - intros R j t c v Tail H1 H Wk. destruct (W R j t c v Tail H1 (proj2 (E _ _ _ _) H) Wk) as (dst & Run & End). exists dst. split;[exact Run|]. apply E. exact End.
Qed.
Lemma visits21 FbN : visitsV (Pnx (dP (ds 7))) (childClock (ds 7) (bT 7)) (Hf 7) (stackV (callV 17 FbN) ((d2,amK)::rowsC 0 8)).
Proof.
 apply (lin3i36_visit.tower_visits _ _ _ _ _ _ _ _ tower21).
 apply (visits_same _ _ _ (lin3x03_calls.callW 17 0 FbN)).
 - intros R u z c. unfold lin3x03_calls.callW. split;[intros [_ H];exact H|intro H;exact (conj (Nat.le_0_l _) H)].
 - exact (lin3x03_calls.call_visitsU 17 (4*m21+11) ltac:(clear;unfold level;lia) lim21 room21 0 ltac:(clear;unfold level;lia) FbN m21 (le_n _)).
Qed.
Lemma pow_z a : Z.of_nat (4^a)=(4^Z.of_nat a)%Z. Proof. rewrite Nat2Z.inj_pow. reflexivity. Qed.
Ltac split_h j e v := pose proof (lin3x12_rows.hv j) as H1;cbn [lin3x12_rows.hz] in H1;pose proof (pow_z e) as H2;change (4^Z.of_nat e)%Z with v in H2;
 revert H1 H2;generalize (Hf j) (4^e);clear;intros;lia.
Lemma tieS j h k q l' qs' P g : 8<=j<=14 -> Hf j=h+k -> qf j=q -> P=dP (ds j) -> (forall i,g i=rowIn (ds j) (bT j) i) ->
 lin3i37_bridge.tcnt l' qs'=k -> lin3i37_bridge.tieOK l' qs' (Pnx (dP (ds j))) (childClock (ds j) (bT j)) h ->
 lin3i37_bridge.tieOK ((ds j,bT j,h)::l') (q::qs') P g (thirdDate h).
Proof.
 intros J EH Eq EP Eg Ek OK. pose proof (rect21 j ltac:(lia)) as R. pose proof (quota21 j) as Q3. rewrite EH,Eq in R. rewrite Eq in Q3.
 exact (lin3i37_inst.tie_step (ds j) (bT j) h k q l' qs' P g _ _ _ _ _ R (base21 j) EP eq_refl Eg Ek Q3 (le_n _) (le_n _) OK).
Qed.
Theorem tie21 : lin3i37_bridge.tieOK lt21 qs21 (Pnx (dP (ds 7))) (childClock (ds 7) (bT 7)) (13*4^8-3).
Proof.
 rewrite <-(lin3i37_inst.third_ten 7).
 apply (tieS 8 _ 2389 1);[clear;lia|split_h 8 7 16384%Z|reflexivity|exact (size21 7 ltac:(clear;lia))|exact (fun i=>link21 7 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 6).
 apply (tieS 9 _ 597 1);[clear;lia|split_h 9 6 4096%Z|reflexivity|exact (size21 8 ltac:(clear;lia))|exact (fun i=>link21 8 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 5).
 apply (tieS 10 _ 149 1);[clear;lia|split_h 10 5 1024%Z|reflexivity|exact (size21 9 ltac:(clear;lia))|exact (fun i=>link21 9 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 4).
 apply (tieS 11 _ 37 1);[clear;lia|split_h 11 4 256%Z|reflexivity|exact (size21 10 ltac:(clear;lia))|exact (fun i=>link21 10 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 3).
 apply (tieS 12 _ 9 1);[clear;lia|split_h 12 3 64%Z|reflexivity|exact (size21 11 ltac:(clear;lia))|exact (fun i=>link21 11 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 2).
 apply (tieS 13 _ 2 1);[clear;lia|split_h 13 2 16%Z|reflexivity|exact (size21 12 ltac:(clear;lia))|exact (fun i=>link21 12 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 1).
 apply (tieS 14 _ 0 2);[clear;lia|split_h 14 1 4%Z|reflexivity|exact (size21 13 ltac:(clear;lia))|exact (fun i=>link21 13 i ltac:(clear;lia))|reflexivity|].
 rewrite <-(lin3i37_inst.third_ten 0).
 destruct (lin3x03_v_i35_ten.tower_ten 17 29 29 0 29 ltac:(unfold level;lia) ltac:(lia) lin3x03_cert.twentyone_cert lin3x03_cert.lifts_twentyone) as (_ & T & _).
 change (ka-6) with 15 in T.
 destruct (T 15 (le_n _)) as (RA & Pay & _).
 change (3*4^(15-15)-3+4^(15-15)*10) with 10 in Pay.
 cbn [lin3i37_bridge.tieOK lin3i37_bridge.tcnt tl hd].
 split;[exact (size21 14 ltac:(clear;lia))|]. split;[reflexivity|].
 split;[intro i;exact (link21 14 i ltac:(clear;lia))|]. split;[exact RA|].
 split;[intros i Hi;apply Pay;change (13*4^0-3+0) with 10 in Hi;exact Hi|].
 split;[clear;lia|]. split;[intros v Hv;exfalso;clear - Hv;lia|exact I].
Qed.
Lemma count21 : lin3i37_bridge.tcnt lt21 qs21=4*2389+1.
Proof. reflexivity. Qed.
Lemma index21 : 13*4^8-3+lin3i37_bridge.tcnt lt21 qs21=Hf 7.
Proof. rewrite count21. symmetry. split_h 7 8 65536%Z. Qed.
Lemma size_top21 : Pnx (dP (ds 7))=lin3i25_sizes.rowP (Pnx (upperP ka)) (S (length lc21)).
Proof. cbn [length]. rewrite (size21 7 ltac:(clear;lia)). exact (lin3i34_ten.dsc_size ka 8). Qed.
Lemma shape21 : lin3h53_stack.moved (lin3i27_grow.rowsUp 17 d2 ds 0 16) 10=lc21++lt21.
Proof. rewrite lin3i37_inst.moved_ten. cbn [lin3i37_inst.rowsTen app]. reflexivity. Qed.
Theorem orbit21 : lin3w09_root.midOrbitR 17 m21 29 lc21 lt21 qs21 (13*4^8-3) (Pnx (dP (ds 7))) (childClock (ds 7) (bT 7)) ws21.
Proof.
 unfold lin3w09_root.midOrbitR. change (ka-6) with 15. rewrite index21.
 split;[exact shape21|].
 split.
 { split;[exact (eq_sym (lin3i37_inst.third_ten 15))|]. split;[exact (eq_sym (lin3i37_inst.third_ten 14))|].
   split;[exact (eq_sym (lin3i37_inst.third_ten 13))|]. split;[exact (eq_sym (lin3i37_inst.third_ten 12))|].
   split;[exact (eq_sym (lin3i37_inst.third_ten 11))|]. split;[exact (eq_sym (lin3i37_inst.third_ten 10))|].
   split;[exact (eq_sym (lin3i37_inst.third_ten 9))|]. split;[exact (eq_sym (lin3i37_inst.third_ten 8))|]. split;[reflexivity|exact I]. }
 split;[reflexivity|].
 split;[exact size_top21|].
 split;[reflexivity|].
 split;[rewrite count21;clear;lia|].
 split;[exact visits21|].
 split;[exact tie21|].
 split;[exact lim21|]. split;[exact room21|].
 exact cutsL21.
Qed.
