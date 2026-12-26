From L3 Require lin3e20_zone lin3e221_loop lin3e227_upper lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e42_fast lin3e549_gate lin3e555_order lin3e565_seed lin3e566_stream lin3e570_ready lin3e570_row lin3e573_order lin3e714_train lin3e716_iter lin3e722_price lin3e9_unit lin3ex6u_c_i41_prices lin3ex6u_c_i43_slots lin3f10_guard lin3f27_link lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i27_grow lin3i27_rect lin3i31_tower lin3i38_kept lin3i41_prices lin3i42_link lin3i42_rows lin3i43_slots lin3w08_rows lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3e42_fast lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_tower.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
From L3 Require Import lin3w08_rows.
Local Notation ka := (level 13).
Local Notation d2 := (d3K (level 13) 25 25 0).
Local Notation ds := (dscG (level 13)).
Local Notation bT := (lin3i27_grow.baseT 13 d2 ds).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 13 d2 ds j)).
Local Notation h17 := (4096*52+2386)%nat.
Local Notation g6 := (4*h17+18)%nat.
Local Notation g5 := (4*g6+99)%nat.
Local Notation g4 := (4*g5+1455)%nat.
Local Notation g3 := (4*g4+(4096*5+2627))%nat.
Local Notation g2x := (4*g3+(4096*90+1711))%nat.
Local Notation m17 := (4*S g2x+(4096*1458+3571))%nat.
Local Notation u2 := (thirdDate (S g2x)).
Local Notation ul := (8+4*S g2x)%nat.
Local Notation uf j := (thirdDate (Hf j)+qf j)%nat.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation RegA := lin3e42_fast.RegA.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Opaque lin3h22_values.amountAt lamT Z.pow.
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
   (lin3ex6u_c_i41_prices.rect_fit d W x U K R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) u HU HK) (gaps_ok fr _) Bg Lo Hi).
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
 destruct (lin3ex6u_c_i43_slots.slot_fee k d W x U K i h Hk El Ek Ep R HU HK) as (Bg & Rn).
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
 pose proof (lin3ex6u_c_i43_slots.slot_word k d W x U K i h Hk El Ek Ep R HU HK) as Bg.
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
 pose proof (lin3ex6u_c_i41_prices.guard_none d W x U K R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h HU HK) as Tk.
 rewrite lin3i41_prices.fields_none.
 split.
 - apply tie_guard;[unfold thirdDate;lia|lia|rewrite gaps_same by exact N;split;[exact Tk|exact (gaps_ok fr 1)]|exact Hi].
 - rewrite tie_front,gaps_same by exact N. exact (gaps_same fr 1 N).
Qed.
End Tie.
