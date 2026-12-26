From L3 Require lin3e20_zone lin3e227_upper lin3e27_geo lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e555_order lin3e565_seed lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e714_train lin3e735_plain lin3e9_unit lin3f10_guard lin3f27_link lin3h42_rect lin3i38_kept lin3i40_toll lin3i41_prices lin3i42_link lin3i43_cut lin3i43_rows lin3i43_slots lin3w03_size lin3w08_guard lin3w10_size.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e20_zone lin3e27_geo lin3e227_upper lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h42_rect lin3i40_toll.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Unset Lia Cache.
Unset Nia Cache.
Definition freeG mg d r u m v f f' : Prop := forall lo hi,(Pnx (dP d)+39<=lo)%nat -> (hi+rowGrow d r u m+4<=limit (dP d))%nat ->
 rowGuardG mg d r u m v f lo hi /\ rowFrontG d r u m v f=f'.
Definition cutFront (q:nat) := match q with 0%nat => FE | 1%nat => FV | _ => F1 end.
Definition tieFront (q:nat) (fr:lin3f27_link.front) := match q with 0%nat => fr | 1%nat => match fr with F1 => FE | _ => FV end | _ => F1 end.
Definition tieIn (q:nat) (fr:lin3f27_link.front) : Prop := match q with 0%nat => fr<>FV | 1%nat => True | 2%nat => fr<>F1 | _ => False end.
Section Coord.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) (5+2*h).
Local Notation r := (x 0%nat).
Local Notation u := (thirdDate h+q)%nat.
Lemma slot_any : (q<=3)%nat -> botOKG (dP d) (FE,3%nat) (cutFields d r h q).
Proof.
 intro Q. destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in R |- *. rewrite lin3i41_prices.fields_none. split;[|exact I].
   exact (lin3i41_prices.guard_none d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h ltac:(lia) ltac:(lia)). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R |- *. exact (proj1 (lin3i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia))). }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E in R |- *. exact (lin3i43_slots.slot_word k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)). }
 assert (E:q=3%nat) by lia. rewrite E in R |- *. exact (lin3i43_slots.slot_pair k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)).
Qed.
Lemma front_cut m f : (q<=3)%nat -> (u<m)%nat -> rowFrontG d r u m (cutFields d r h q) f=(cutFront q,3%nat).
Proof.
 intros Q H. pose proof (lin3i43_slots.coord_lam d i El) as L.
 destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in H |- *. exact (lin3w08_guard.front_none _ _ _ _ _ _ H). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R,H |- *. pose proof (proj2 (lin3i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia))) as Rn.
   unfold lin3i42_link.rowFrontG. destruct (m-(thirdDate h+1))%nat eqn:M;[exfalso;lia|]. rewrite (lin3i41_prices.fields_fee d r h L).
   unfold lin3i42_link.botG. rewrite Rn. reflexivity. }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E. unfold lin3i42_link.rowFrontG. rewrite (lin3i41_prices.fields_word d r h L). reflexivity. }
 assert (E:q=3%nat) by lia. rewrite E in H |- *. exact (lin3w08_guard.front_pair _ _ _ _ _ _ H L).
Qed.
Theorem cut_guardA (m jT:nat) (V mg:Z) fr lo hi :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> (jT+2<=u/2)%nat -> vL (lamT i) (kapT k i) r=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) u jT*V -> (2*(8*k+64+8*i)<=u)%nat -> 1<=mg<=20 ->
 (Pnx (dP d)+39<=lo)%nat -> (hi+rowGrow d r u m+3<=limit (dP d))%nat ->
 rowGuardG mg d r u m (cutFields d r h q) (fr,3%nat) lo hi.
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub Mg Lo Hi.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,(dlam d*y+dkap d) mod 4=3) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (Tw:tollL (dP d)<=valueAt d r u jT).
 { destruct R as (D & _). apply (lin3i43_cut.toll_at d r u jT V D).
   - rewrite Ep. exact (lin3e38_lvl.regPL k (S i) ltac:(lia)).
   - rewrite El. exact (lin3e40_w4.lamT_ge i).
   - rewrite El,Ek,Ep. exact (lin3i40_toll.kap_const k i ltac:(lia)).
   - clear - J2. pose proof (Nat.Div0.div_le_upper_bound u 2 u ltac:(lia)). lia.
   - rewrite El,Ek. exact EV.
   - rewrite El,Ep. exact G. }
 destruct (lin3i43_rows.rOKn mg Mg) as (R0 & R1).
 assert (HK:(u/2<=S (5+2*h))%nat).
 { unfold thirdDate. apply (Nat.le_trans _ ((0+(6+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Q;lia|]. rewrite Nat.div_add by discriminate. clear. change (0/2)%nat with 0%nat. lia. }
 exact (proj1 (lin3i43_cut.rect_guard d W x (8+4*h+q) (5+2*h) i u m jT k mg _ fr lo hi R Ra El Lu Co Age
   P4 Rs Tl ltac:(clear - Ub;lia) ltac:(unfold thirdDate;clear;lia) HK UM Pos (conj J2 Tw) Hk HI Ep Ek Ub R0 R1 (slot_any Q) Lo Hi)).
Qed.
Theorem cut_free (m jT:nat) (V mg:Z) fr :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> (jT+2<=u/2)%nat -> vL (lamT i) (kapT k i) r=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) u jT*V -> (2*(8*k+64+8*i)<=u)%nat -> 1<=mg<=1000 ->
 freeG mg d r u m (cutFields d r h q) (fr,3%nat) (cutFront q,3%nat).
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub Mg lo hi Lo Hi.
 assert (A:lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 split;[|exact (front_cut m _ Q UM)].
 apply (lin3w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|].
 exact (cut_guardA m jT V 1 fr lo hi HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub ltac:(lia) Lo ltac:(clear - Hi;lia)).
Qed.
Theorem tie_free (mg:Z) fr : tieIn q fr -> 1<=mg<=1000 ->
 freeG mg d r u u (cutFields d r h q) (fr,3%nat) (tieFront q fr,3%nat).
Proof.
 intros T Mg lo hi Lo Hi. assert (A:lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 pose proof (lin3w03_size.tie_grow d r u) as G.
 assert (C:lin3w08_guard.ceil d hi u) by (unfold lin3w08_guard.ceil;revert Hi G;generalize (rowGrow d r u u) (limit (dP d));clear;intros;lia). clear G Hi.
 assert (B:rowGuardG 1 d r u u (cutFields d r h q) (fr,3%nat) lo hi /\ rowFrontG d r u u (cutFields d r h q) (fr,3%nat)=(tieFront q fr,3%nat)).
 { destruct (Nat.eq_dec q 0) as [E|N0].
   { rewrite E in R,T,C |- *. exact (lin3w08_guard.tie_none k i d W x _ _ h 1 lo hi Hk El Ek Ep R ltac:(lia) Lo fr T ltac:(lia) ltac:(lia) C). }
   destruct (Nat.eq_dec q 1) as [E|N1].
   { rewrite E in R,T,C |- *. exact (lin3w08_guard.tie_fee k i d W x _ _ h 1 lo hi Hk El Ek Ep R ltac:(lia) Lo fr ltac:(lia) ltac:(lia) C). }
   destruct (Nat.eq_dec q 2) as [E|N2].
   { rewrite E in R,T,C |- *. exact (lin3w08_guard.tie_word k i d W x _ _ h 1 lo hi Hk El Ek Ep R ltac:(lia) Lo fr T ltac:(lia) ltac:(lia) C). }
   exfalso. destruct q as [|[|[|?]]];[apply N0|apply N1|apply N2|exact T];reflexivity. }
 split;[exact (lin3w10_size.mg_free 1 mg _ _ _ _ _ _ _ _ (proj1 A) (proj2 A) (proj1 B))|exact (proj2 B)].
Qed.
End Coord.
