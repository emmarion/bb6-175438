From L3 Require lin3e20_zone lin3e227_upper lin3e27_geo lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e555_order lin3e565_pass lin3e565_seed lin3e566_core lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e573_order lin3e579_class lin3e695_drop lin3e714_train lin3e722_price lin3e725_tag lin3e9_unit lin3f10_guard lin3f27_link lin3h101_row lin3h42_rect lin3h78_wide lin3i37_inst lin3i37_row lin3i38_kept lin3i40_toll lin3i41_prices lin3i42_link lin3i42_rows lin3i43_cut lin3i43_rows lin3i43_slots lin3w08_token lin3w09_rect.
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
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Opaque lin3h22_values.amountAt lamT Z.pow.
Section Lean.
Variables (d:ldat) (W:Z) (x:nat->Z) (U K h:nat).
Hypothesis R : rowRect d W x U K.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis P4 : (dP d mod 4=0)%nat.
Hypothesis Rs : forall y,(dlam d*y+dkap d) mod 4=3.
Hypothesis HU : (7+4*h<=U)%nat.
Hypothesis HK : (3+2*h<=K)%nat.
Hypothesis X0 : 0<=rowPrice d (x 0%nat) (8+4*h).
Hypothesis X5 : 5*rowPrice d (x 0%nat) (8+4*h)<=2*4^Z.of_nat (dP d).
Lemma half8 : ((8+4*h)/2=4+2*h)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 _ 0);lia. Qed.
Lemma plain_lean : lin3e725_tag.plainRow d (x 0%nat).
Proof. exact (conj (lin3i37_row.rect_viable d W x U K R) (conj P4 Rs)). Qed.
Lemma lean_digit : rowPrice d (x 0%nat) (8+4*h) mod 4=3.
Proof. apply (lin3e725_tag.plain_digit d (x 0%nat) (8+4*h) ((8+4*h)/2) plain_lean). rewrite half8. lia. Qed.
Theorem gap_lean : lin3h101_row.tokenGap (dP d) (rowGap d (x 0%nat) h).
Proof.
 assert (L2:2<=dlam d) by (destruct Ra as (L & _);clear - L;lia).
 pose proof (proj1 (proj2 R)) as Rg.
 rewrite <-(lin3e570_block.kept_gap d (x 0%nat) h L2).
 unfold lin3e570_slots.keptAt,lin3e570_slots.feeAt,lin3e565_pass.returnGap,lin3e566_core.localDate.
 replace (5+4*h+3)%nat with (8+4*h)%nat by lia.
 assert (Eb:earlyPrice (dP d) (rowPrice d (x 0%nat) (S (5+4*h)))).
 { apply (lin3i41_prices.rect_early d W x U K R Rs P4);[lia|lia|rewrite <-(Nat.div_unique (S (5+4*h)) 2 (2*h+3) 0) by lia;lia]. }
 assert (Ec:earlyPrice (dP d) (rowPrice d (x 0%nat) (S (S (5+4*h))))).
 { apply (lin3i41_prices.rect_early d W x U K R Rs P4);[lia|lia|rewrite <-(Nat.div_unique (S (S (5+4*h))) 2 (2*h+3) 1) by lia;lia]. }
 eexists. split;[exact (lin3w08_token.returned_lean (dP d) _ _ _ Rg P4 Eb Ec X0 X5 lean_digit)|].
 rewrite Z2N.inj_sub by (clear;lia). reflexivity.
Qed.
Lemma half9 : (thirdDate h/2=4+2*h)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 _ 1);unfold thirdDate;lia. Qed.
Theorem fit_lean : lin3e725_tag.pricesFit d (x 0%nat) (thirdDate h) (thirdDate h/2).
Proof.
 rewrite half9. replace (thirdDate h) with (S (8+4*h)) by (unfold thirdDate;lia).
 apply (lin3e725_tag.tags_before d (x 0%nat) (8+4*h) (4+2*h) plain_lean ltac:(lia)).
 intros j J. pose proof (proj1 plain_lean) as (D & Sz & C & _).
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order d (x 0%nat) (8+4*h) j (8+4*h) ((8+4*h)/2) D C _ _ (le_n _) _) _);[lia|rewrite half8;lia|rewrite half8;lia|].
 change (valueAt d (x 0%nat) (8+4*h) ((8+4*h)/2)) with (rowPrice d (x 0%nat) (8+4*h)).
 pose proof (lin3h78_wide.ap_form (dP d) Sz) as A.
 pose proof (lin3w09_rect.four_big (dP d) (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 10 976) eq_refl) (proj1 Sz))) as F.
 pose proof (proj1 Sz) as S9. revert X0 X5 A F S9. generalize (rowPrice d (x 0%nat) (8+4*h)) (4^Z.of_nat (dP d)) (APz (dP d)) (dP d). clear. intros. lia.
Qed.
Theorem slot_lean : botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 0).
Proof.
 rewrite lin3i41_prices.fields_none. unfold lin3i42_link.botOKG. split;[|exact I].
 exact (lin3h101_row.token_tagged _ _ gap_lean).
Qed.
End Lean.
Theorem lean_cut (k:nat) d W x U K h i m j V mg (fr:lin3f27_link.front) lo hi :
 (7<=k)%nat -> (i<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (dh d<=40)%nat -> (100<=thirdDate h)%nat -> (7+4*h<=U)%nat -> (3+2*h<=K)%nat ->
 0<=rowPrice d (x 0%nat) (8+4*h) -> 5*rowPrice d (x 0%nat) (8+4*h)<=2*4^Z.of_nat (dP d) ->
 tollL (dP d)<=rowPrice d (x 0%nat) (thirdDate h) -> (thirdDate h<m)%nat ->
 valueAt d (x 0%nat) (m-1) 0<=APz (dP d) ->
 (j+2<=thirdDate h/2)%nat -> vL (lamT i) (kapT k i) (x 0%nat)=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) (thirdDate h) j*V ->
 (2*(8*k+64+8*i)<=thirdDate h)%nat -> 1<=mg<=20 ->
 (Pnx (dP d)+39<=lo)%nat -> (hi+lin3f27_link.rowGrow d (x 0%nat) (thirdDate h) m+3<=lin3e714_train.limit (dP d))%nat ->
 rowGuardG mg d (x 0%nat) (thirdDate h) m (cutFields d (x 0%nat) h 0) (fr,3%nat) lo hi.
Proof.
 intros Hk HI El Ek Ep R Ra Lu Co Dh U100 HU HK X0 X5 Tl UM Pos J2 EV G Ub Mg Lo Hi.
 pose proof (lin3i43_slots.coord_mod k d i Ep) as P4. pose proof (lin3i43_slots.coord_res k d i Hk El Ek) as Rs.
 pose proof (lin3i37_row.rect_viable d W x U K R) as Vi.
 pose proof (lin3i37_row.marked_age d (x 0%nat) (thirdDate h) i (proj1 Vi) Co El (lin3i37_inst.age_big d i _ Dh U100)) as Mk.
 pose proof (fit_lean d W x U K h R P4 Rs HU HK X0 X5) as Pf.
 pose proof (slot_lean d W x U K h R Ra P4 Rs HU HK X0 X5) as Bg.
 assert (Tw:(j+2<=thirdDate h/2)%nat /\ tollL (dP d)<=valueAt d (x 0%nat) (thirdDate h) j).
 { split;[exact J2|]. destruct R as (D & _). apply (lin3i43_cut.toll_at d (x 0%nat) (thirdDate h) j V D).
   - rewrite Ep. exact (lin3e38_lvl.regPL k (S i) ltac:(lia)).
   - rewrite El. exact (lin3e40_w4.lamT_ge i).
   - rewrite El,Ek,Ep. exact (kap_const k i ltac:(lia)).
   - pose proof (Nat.Div0.div_le_upper_bound (thirdDate h) 2 (thirdDate h) ltac:(lia)). lia.
   - rewrite El,Ek. exact EV.
   - rewrite El,Ep. exact G. }
 destruct (lin3i43_rows.rOKn mg Mg) as (R0 & R1).
 assert (T2:(2<=thirdDate h)%nat) by lia.
 eapply lin3i43_cut.cut_guard;eassumption.
Qed.
Lemma front_none d r u m h f : (u<m)%nat -> rowFrontG d r u m (cutFields d r h 0) f=(FE,3%nat).
Proof. intro H. unfold lin3i42_link.rowFrontG. destruct (m-u)%nat eqn:E;[exfalso;lia|]. rewrite lin3i41_prices.fields_none. reflexivity. Qed.
Lemma front_pair d r u m h f : (u<m)%nat -> 2<=dlam d -> rowFrontG d r u m (cutFields d r h 3) f=(F1,3%nat).
Proof. intros H L. unfold lin3i42_link.rowFrontG. rewrite (lin3i43_slots.fields_pair d r h L). reflexivity. Qed.
Section Tie.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (U K h:nat) (mg:Z) (lo hi:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x U K.
Hypothesis Mg : 1<=mg<=40.
Hypothesis Lo : (Pnx (dP d)+39<=lo)%nat.
Local Notation r := (x 0%nat).
Definition ceil u : Prop := (hi+(u+3*dP d+10)+3<=lin3e714_train.limit (dP d))%nat.
Lemma p128 : (128<=dP d)%nat.
Proof. pose proof (proj1 (proj1 (proj1 (proj2 R)))) as S9. clear - S9. lia. Qed.
Lemma tie_front u v f : rowFrontG d r u u v f=lin3i42_link.botG (lin3i42_link.gapsG f (u/2)) v.
Proof. unfold lin3i42_link.rowFrontG. rewrite Nat.sub_diag. reflexivity. Qed.
Lemma gaps_same fr c : fr<>FV -> lin3i42_link.gapsG (fr,3%nat) c=(fr,3%nat).
Proof. intro N. destruct c;[reflexivity|]. destruct fr;[reflexivity|reflexivity|exfalso;apply N;reflexivity]. Qed.
Lemma gaps_v c : (1<=c)%nat -> lin3i42_link.gapsG (FV,3%nat) c=(FE,3%nat).
Proof. destruct c;[intro H;exfalso;lia|reflexivity]. Qed.
Lemma gaps_ok fr c : lin3i42_link.gapsOKG (fr,3%nat) c.
Proof. destruct c;[exact I|]. destruct fr;[exact I|exact I|left;reflexivity]. Qed.
Lemma tie_guard u v fr : (u<=S U)%nat -> (u/2<=S K)%nat -> botOKG (dP d) (lin3i42_link.gapsG (fr,3%nat) (u/2)) v -> ceil u ->
 rowGuardG mg d r u u v (fr,3%nat) lo hi.
Proof.
 intros HU HK Bg Hi. assert (R0:lin3f10_guard.rOK mg) by (unfold lin3f10_guard.rOK;clear - Mg;lia). assert (R1:lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 exact (lin3i42_rows.guard_tie mg d r u v (fr,3%nat) lo hi R0 R1 p128
   (lin3i41_prices.rect_fit d W x U K R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) u HU HK) (gaps_ok fr _) Bg Lo Hi).
Qed.
Lemma th q : (q<=2 -> (thirdDate h+q)/2<=5+2*h /\ 1<=(thirdDate h+q)/2)%nat.
Proof.
 intro Q. unfold thirdDate. split.
 - apply (Nat.le_trans _ ((1+(5+2*h)*2)/2));[apply Nat.Div0.div_le_mono;lia|]. rewrite Nat.div_add by lia. change (1/2)%nat with 0%nat. lia.
 - apply Nat.div_le_lower_bound;lia.
Qed.
Theorem tie_fee fr : (9+4*h<=U)%nat -> (4+2*h<=K)%nat -> ceil (thirdDate h+1) ->
 rowGuardG mg d r (thirdDate h+1) (thirdDate h+1) (cutFields d r h 1) (fr,3%nat) lo hi /\
 rowFrontG d r (thirdDate h+1) (thirdDate h+1) (cutFields d r h 1) (fr,3%nat)=(match fr with F1 => FE | _ => FV end,3%nat).
Proof.
 intros HU HK Hi. destruct (th 1 ltac:(lia)) as [T1 T2].
 destruct (lin3i43_slots.slot_fee k d W x U K i h Hk El Ek Ep R HU HK) as (Bg & Rn).
 pose proof (lin3i41_prices.fields_fee d r h (lin3i43_slots.coord_lam d i El)) as Ff. rewrite Ff in Bg. rewrite Ff.
 unfold lin3i42_link.botOKG in Bg. destruct Bg as (_ & _ & B3 & B4).
 split.
 - apply tie_guard;[unfold thirdDate;lia|lia| |exact Hi].
   destruct fr;[rewrite gaps_same by discriminate|rewrite gaps_same by discriminate|rewrite gaps_v by exact T2];
    (split;[reflexivity|split;[discriminate|split;[exact B3|exact B4]]]).
 - rewrite tie_front. destruct fr;[rewrite gaps_same by discriminate|rewrite gaps_same by discriminate|rewrite gaps_v by exact T2];
    unfold lin3i42_link.botG;cbn [fst];rewrite Rn;reflexivity.
Qed.
Theorem tie_word fr : fr<>F1 -> (10+4*h<=U)%nat -> (5+2*h<=K)%nat -> ceil (thirdDate h+2) ->
 rowGuardG mg d r (thirdDate h+2) (thirdDate h+2) (cutFields d r h 2) (fr,3%nat) lo hi /\
 rowFrontG d r (thirdDate h+2) (thirdDate h+2) (cutFields d r h 2) (fr,3%nat)=(F1,3%nat).
Proof.
 intros N HU HK Hi. destruct (th 2 ltac:(lia)) as [T1 T2].
 pose proof (lin3i43_slots.slot_word k d W x U K i h Hk El Ek Ep R HU HK) as Bg.
 assert (Eg:lin3i42_link.gapsG (fr,3%nat) ((thirdDate h+2)/2)=(FE,3%nat)).
 { destruct fr;[apply gaps_same;discriminate|exfalso;apply N;reflexivity|exact (gaps_v _ T2)]. }
 split.
 - apply tie_guard;[unfold thirdDate;lia|lia|rewrite Eg;exact Bg|exact Hi].
 - rewrite tie_front,Eg,(lin3i41_prices.fields_word d r h (lin3i43_slots.coord_lam d i El)). reflexivity.
Qed.
Theorem tie_none fr : fr<>FV -> (8+4*h<=U)%nat -> (4+2*h<=K)%nat -> ceil (thirdDate h+0) ->
 rowGuardG mg d r (thirdDate h+0) (thirdDate h+0) (cutFields d r h 0) (fr,3%nat) lo hi /\
 rowFrontG d r (thirdDate h+0) (thirdDate h+0) (cutFields d r h 0) (fr,3%nat)=(fr,3%nat).
Proof.
 intros N HU HK Hi. destruct (th 0 ltac:(lia)) as [T1 T2].
 pose proof (lin3i41_prices.guard_none d W x U K R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h HU HK) as Tk.
 rewrite lin3i41_prices.fields_none.
 split.
 - apply tie_guard;[unfold thirdDate;lia|lia|rewrite gaps_same by exact N;split;[exact Tk|exact (gaps_ok fr 1)]|exact Hi].
 - rewrite tie_front,gaps_same by exact N. exact (gaps_same fr 1 N).
Qed.
End Tie.
